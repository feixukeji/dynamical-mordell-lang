import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Jordan bound, profinite stabilization, and deck transformations of the fixed cover (§15.3)

Formalizes §15.3 (`main.tex` lines 3281–3380):
- Part 1: `lem:jordan` — algebraic dependence of two relatively algebraically closed 1-variable
  curve fields forces equality (`rel_alg_closed_eq_of_dep`), hence dependence of `B` and `σ⁻¹ B`
  implies `σ B ⊂ B` (`rel_alg_closed_dep_shift_sub`, contradicting `prop:fibration`), and combining
  K3/Enriques bounded `|Aut|`, abelian `GL_4(ℤ)` translation index, and Cremona Jordan yields
  infinitely many `n` with an abelian subgroup of `G_n` of index `≤ J` (`lem_jordan`).
- Part 2: Profinite inverse limit `ProfiniteInvSystem` of `G_n`, Cantor diagonalization to a
  compatible closed abelian subgroup `A ≤ G_lim` of index `≤ J`
  (`profinite_abelian_subgroup_of_bounded_jordan`), stabilizer chain coset factorization
  `P_k = (P_k ∩ A) P_{k+l}` (`stabilizer_chain_coset_factorization`), regularity of abelian
  transitive permutation groups (`abelian_transitive_regular`), and the uniform level-order bound
  `|G_l| ≤ J δ^l` (`profinite_level_card_le`).
- Part 3: `lem:stabilize` — normal closure tower `M_n` (`σ^n K_0`), stabilization `M_n = M`
  with `σ M ⊂ M`, `[M : σ M] = δ`, `[M : σ^n M] = δ^n`, `M / σ^n M` is Galois with
  `Γ_n = Gal(M / σ^n M)` of order `δ^n`, and restriction homomorphism `χ_n : Γ_n →* Γ_{n-1}`
  (`lem_stabilize`).
- Part 4: `eq:deck` — surjectivity of `χ_n : Γ_n →* Γ_{n-1}` (`chi_surjective`) and deck
  identities `h^n ∘ γ = h^n` and `h ∘ γ = χ_n(γ) ∘ h` (`eq_deck`).
-/

noncomputable section

namespace DML.FixedCoverGalois

open Filter Set

/-! ### Part 1: `lem:jordan` (`main.tex`, lines 3289–3322) -/

section Jordan

/-- Evaluating `q ∈ k[X]` at an element `b ∈ B₀` of a `k`-subalgebra `B₀ ≤ K₀` commutes with
mapping `q` into `Polynomial B₀`. -/
private theorem eval₂_subalgebra_eq {k K₀ : Type*} [Field k] [Field K₀] [Algebra k K₀]
    (B₀ : Subalgebra k K₀) {b : K₀} (hb : b ∈ B₀) (q : Polynomial k) :
    Polynomial.eval₂ (algebraMap k K₀) b q =
      Polynomial.eval₂ B₀.val.toRingHom (⟨b, hb⟩ : B₀) (q.map (algebraMap k B₀)) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [Polynomial.map_add, Polynomial.eval₂_add, h₁, h₂]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial]
    rfl

/-- Swapping the two variables `X₁ ↔ X₂` on `k[X₁][X₂]`. -/
private def swapBiv {k : Type*} [CommRing k] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

private theorem swapBiv_monomial {k : Type*} [CommRing k] (n : ℕ) (q : Polynomial k) :
    swapBiv (Polynomial.monomial n q) =
      q.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X * (Polynomial.C Polynomial.X) ^ n := by
  simp only [swapBiv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

private theorem swapBiv_eval₂ {k K₀ : Type*} [CommRing k] [CommRing K₀] [Algebra k K₀]
    (P : Polynomial (Polynomial k)) (b c : K₀) :
    (swapBiv P).eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) c) b =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) b) c := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    have hadd : swapBiv (p₁ + p₂) = swapBiv p₁ + swapBiv p₂ := map_add swapBiv p₁ p₂
    rw [hadd, Polynomial.eval₂_add, h₁, h₂, ← Polynomial.eval₂_add]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      have hm : Polynomial.monomial n (q₁ + q₂) =
          Polynomial.monomial n q₁ + Polynomial.monomial n q₂ := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_add, add_mul]
      have hm' : swapBiv (Polynomial.monomial n (q₁ + q₂)) =
          swapBiv (Polynomial.monomial n q₁) + swapBiv (Polynomial.monomial n q₂) := by
        rw [hm, map_add]
      rw [hm', Polynomial.eval₂_add, h₁, h₂]
      conv_rhs => rw [hm, Polynomial.eval₂_add]
    | monomial i a =>
      simp only [swapBiv_monomial, Polynomial.eval₂_monomial, RingHom.comp_apply,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

private theorem swapBiv_involutive {k : Type*} [CommRing k] :
    Function.Involutive (@swapBiv k _) := by
  intro P
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    have hadd1 : swapBiv (p₁ + p₂) = swapBiv p₁ + swapBiv p₂ := map_add swapBiv p₁ p₂
    have hadd2 : swapBiv (swapBiv p₁ + swapBiv p₂) = swapBiv (swapBiv p₁) + swapBiv (swapBiv p₂) :=
      map_add swapBiv _ _
    rw [hadd1, hadd2, h₁, h₂]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      have hm : Polynomial.monomial n (q₁ + q₂) =
          Polynomial.monomial n q₁ + Polynomial.monomial n q₂ := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_add, add_mul]
      have hm1 : swapBiv (Polynomial.monomial n (q₁ + q₂)) =
          swapBiv (Polynomial.monomial n q₁) + swapBiv (Polynomial.monomial n q₂) := by
        rw [hm, map_add]
      rw [hm1, map_add, h₁, h₂, hm]
    | monomial i a =>
      have hL : swapBiv (Polynomial.monomial n (Polynomial.monomial i a)) =
          Polynomial.C (Polynomial.C a) * Polynomial.X ^ i * (Polynomial.C Polynomial.X) ^ n := by
        simp only [swapBiv_monomial, Polynomial.eval₂_monomial, RingHom.comp_apply,
          Polynomial.C_mul_X_pow_eq_monomial]
      have hC : swapBiv (Polynomial.C (Polynomial.C a) * (Polynomial.X : Polynomial (Polynomial k)) ^ i *
          (Polynomial.C Polynomial.X) ^ n) =
          Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X) ^ i * Polynomial.X ^ n := by
        have h1 : swapBiv (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C a) := by
          simp [swapBiv]
        have h2 : swapBiv ((Polynomial.X : Polynomial (Polynomial k)) ^ i) = (Polynomial.C Polynomial.X) ^ i := by
          rw [map_pow]; simp [swapBiv]
        have h3 : swapBiv ((Polynomial.C Polynomial.X : Polynomial (Polynomial k)) ^ n) = Polynomial.X ^ n := by
          rw [map_pow]; simp [swapBiv]
        rw [map_mul, map_mul, h1, h2, h3]
      have hmon : ∀ u v : ℕ,
          Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X) ^ v * Polynomial.X ^ u =
            Polynomial.monomial u (Polynomial.monomial v a) := fun u v => by
        calc Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X) ^ v * Polynomial.X ^ u
            = Polynomial.C (Polynomial.C a) * Polynomial.C (Polynomial.X ^ v) * Polynomial.X ^ u := by
              rw [Polynomial.C_pow]
          _ = Polynomial.C (Polynomial.C a * Polynomial.X ^ v) * Polynomial.X ^ u := by
              rw [← map_mul]
          _ = Polynomial.C (Polynomial.monomial v a) * Polynomial.X ^ u := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial]
          _ = Polynomial.monomial u (Polynomial.monomial v a) :=
              Polynomial.C_mul_X_pow_eq_monomial
      rw [hL, hC, ← hmon n i]

/-- **Bivariate algebraic dependence in both directions**:
if `P ∈ k[X][Y]` is nonzero and vanishes at `(b, c)` where both `b` and `c` are transcendental
over `k`, then `c` is algebraic over `k(b)` and `b` is algebraic over `k(c)`. -/
theorem bivariate_dep_both_ways {k K₀ : Type*} [Field k] [Field K₀] [Algebra k K₀]
    {b c : K₀} (hb : Transcendental k b) (hc : Transcendental k c)
    {P : Polynomial (Polynomial k)} (hP0 : P ≠ 0)
    (hP : P.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) b) c = 0) :
    IsAlgebraic (Algebra.adjoin k ({b} : Set K₀)) c ∧
      IsAlgebraic (Algebra.adjoin k ({c} : Set K₀)) b := by
  have eval_ne : ∀ {x : K₀}, Transcendental k x → ∀ q : Polynomial k, q ≠ 0 →
      Polynomial.eval₂ (algebraMap k K₀) x q ≠ 0 := fun {x} hx q hq h0 =>
    hx ⟨q, hq, h0⟩
  have aux : ∀ {x y : K₀}, Transcendental k x →
      ∀ {R : Polynomial (Polynomial k)}, R ≠ 0 →
        R.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) x) y = 0 →
        IsAlgebraic (Algebra.adjoin k ({x} : Set K₀)) y := by
    intro x y hx R hR0 hR
    let B₀ : Subalgebra k K₀ := Algebra.adjoin k ({x} : Set K₀)
    have hx_mem : x ∈ B₀ := Algebra.subset_adjoin rfl
    let evB : Polynomial k →+* B₀ := Polynomial.eval₂RingHom (algebraMap k B₀) (⟨x, hx_mem⟩ : B₀)
    let QB : Polynomial B₀ := R.map evB
    have hQB_val : ∀ y₀ : K₀, (QB.map B₀.val.toRingHom).eval y₀ =
        R.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) x) y₀ := fun y₀ => by
      dsimp only [QB]
      rw [Polynomial.eval_map, Polynomial.eval₂_map]
      have hcomp : B₀.val.toRingHom.comp evB = Polynomial.eval₂RingHom (algebraMap k K₀) x := by
        ext r
        · simp [evB]
        · simp [evB]
      rw [hcomp]
    have hQB_ne : QB ≠ 0 := by
      intro h0
      have hlc0 : QB.coeff R.natDegree = 0 := by rw [h0]; simp
      have hlc_eq : QB.coeff R.natDegree = evB (R.coeff R.natDegree) := by
        dsimp only [QB]; rw [Polynomial.coeff_map]
      have hlc_ne : R.coeff R.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hR0 |> fun h => by rwa [Polynomial.leadingCoeff] at h
      have hval0 : B₀.val (QB.coeff R.natDegree) = 0 := by rw [hlc0, map_zero]
      rw [hlc_eq] at hval0
      have hev_eq : B₀.val (evB (R.coeff R.natDegree)) =
          Polynomial.eval₂ (algebraMap k K₀) x (R.coeff R.natDegree) := by
        simp [evB]
      rw [hev_eq] at hval0
      exact eval_ne hx (R.coeff R.natDegree) hlc_ne hval0
    refine ⟨QB, hQB_ne, ?_⟩
    rw [Polynomial.aeval_def]
    have hae : (algebraMap B₀ K₀) = B₀.val.toRingHom := rfl
    rw [hae, Polynomial.eval₂_eq_eval_map, hQB_val y]
    exact hR
  have hswap_ne : swapBiv P ≠ 0 := fun h0 => hP0 (by
    have hinv := swapBiv_involutive P
    rw [h0] at hinv
    have hzero : swapBiv (0 : Polynomial (Polynomial k)) = 0 := map_zero swapBiv
    rw [hzero] at hinv
    exact hinv.symm)
  have hswap_eval : (swapBiv P).eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) c) b = 0 := by
    rw [swapBiv_eval₂, hP]
  exact ⟨aux hb hP0 hP, aux hc hswap_ne hswap_eval⟩

/-- Lift algebraicity from `k(b)` to any intermediate field `B` containing `b`. -/
private theorem isAlgebraic_of_adjoin_le {k K₀ : Type*} [Field k] [Field K₀] [Algebra k K₀]
    (B : IntermediateField k K₀) {b x : K₀} (hbB : b ∈ B)
    (hx : IsAlgebraic (Algebra.adjoin k ({b} : Set K₀)) x) :
    IsAlgebraic B x := by
  obtain ⟨Q, hQ0, hQx⟩ := hx
  let B₀ : Subalgebra k K₀ := Algebra.adjoin k ({b} : Set K₀)
  have hle : B₀ ≤ B.toSubalgebra := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hbB
  let evB : B₀ →+* B := (Subalgebra.inclusion hle).toRingHom
  let QB : Polynomial B := Q.map evB
  have hQB_ne : QB ≠ 0 := fun h0 => hQ0 (by
    rw [← Polynomial.map_zero evB] at h0
    exact Polynomial.map_injective evB (Subalgebra.inclusion_injective hle) h0)
  refine ⟨QB, hQB_ne, ?_⟩
  rw [Polynomial.aeval_def]
  have h1 : QB.eval₂ (algebraMap B K₀) x = Q.eval₂ (B.val.toRingHom.comp evB) x := by
    dsimp only [QB]
    rw [Polynomial.eval₂_map]
    rfl
  have h2 : B.val.toRingHom.comp evB = B₀.val.toRingHom := by
    ext r; rfl
  rw [h1, h2]
  exact hQx

/-- Over an algebraically closed base field `k`, any element of `K₀` not in `k` is transcendental
over `k`. -/
theorem transcendental_of_isAlgClosed_of_not_mem {k K₀ : Type*} [Field k] [IsAlgClosed k]
    [Field K₀] [Algebra k K₀] {x : K₀} (hx : x ∉ (⊥ : IntermediateField k K₀)) :
    Transcendental k x := by
  intro halg
  have hint : IsIntegral k x := IsAlgebraic.isIntegral halg
  have hirr : Irreducible (minpoly k x) := minpoly.irreducible hint
  have hdeg : (minpoly k x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  have hne : minpoly k x ≠ 0 := minpoly.ne_zero hint
  have hlc : (minpoly k x).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hlin : minpoly k x = Polynomial.C (minpoly k x).leadingCoeff * Polynomial.X +
      Polynomial.C ((minpoly k x).coeff 0) := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)
    have h2 : (minpoly k x).coeff 1 = (minpoly k x).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    simpa [h2, add_comm] using h1
  have heval : Polynomial.aeval x (minpoly k x) = 0 := minpoly.aeval k x
  rw [hlin] at heval
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at heval
  change algebraMap k K₀ (minpoly k x).leadingCoeff * x +
      algebraMap k K₀ ((minpoly k x).coeff 0) = 0 at heval
  have hlcK : algebraMap k K₀ (minpoly k x).leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap k K₀) (algebraMap k K₀).injective).mpr hlc
  have hxeq : x = algebraMap k K₀ (-(minpoly k x).coeff 0 / (minpoly k x).leadingCoeff) := by
    rw [map_div₀, map_neg, eq_div_iff hlcK]
    linear_combination heval
  apply hx
  rw [hxeq]
  exact IntermediateField.algebraMap_mem ⊥ _

/-- **Dependence of two relatively algebraically closed 1-variable curve fields forces equality
(`main.tex`, lines 3309–3312)**:
let `B, C : IntermediateField k K₀` be relatively algebraically closed in `K₀`, with generators
`b ∈ B`, `c ∈ C` transcendental over `k` such that `B` is algebraic over `k(b)` and `C` is
algebraic over `k(c)`. If there is a nonzero polynomial `P ∈ k[X][Y]` with `P(b, c) = 0`, then
`B = C`. -/
theorem rel_alg_closed_eq_of_dep {k K₀ : Type*} [Field k] [Field K₀] [Algebra k K₀]
    (B C : IntermediateField k K₀)
    (hB_closed : ∀ x : K₀, IsAlgebraic B x → x ∈ B)
    (hC_closed : ∀ x : K₀, IsAlgebraic C x → x ∈ C)
    {b c : K₀} (hbB : b ∈ B) (hcC : c ∈ C)
    (hb_trans : Transcendental k b) (hc_trans : Transcendental k c)
    (hB_gen : ∀ x ∈ B, IsAlgebraic (Algebra.adjoin k ({b} : Set K₀)) x)
    (hC_gen : ∀ x ∈ C, IsAlgebraic (Algebra.adjoin k ({c} : Set K₀)) x)
    {P : Polynomial (Polynomial k)} (hP0 : P ≠ 0)
    (hP : P.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) b) c = 0) :
    B = C := by
  obtain ⟨hcb, hbc⟩ := bivariate_dep_both_ways hb_trans hc_trans hP0 hP
  have hcB : c ∈ B := hB_closed c (isAlgebraic_of_adjoin_le B hbB hcb)
  have hbC : b ∈ C := hC_closed b (isAlgebraic_of_adjoin_le C hcC hbc)
  have hC_le_B : C ≤ B := fun x hx =>
    hB_closed x (isAlgebraic_of_adjoin_le B hcB (hC_gen x hx))
  have hB_le_C : B ≤ C := fun x hx =>
    hC_closed x (isAlgebraic_of_adjoin_le C hbC (hB_gen x hx))
  exact le_antisymm hB_le_C hC_le_B

/-- **Dependence of `B` and `σ⁻¹ B` implies `σ B ⊂ B` (`main.tex`, lines 3310–3312)**:
if `σ : K₀ ≃ₐ[k] K₀` is an automorphism of `K₀` over an algebraically closed base field `k`,
`B : IntermediateField k K₀` is a 1-variable curve field relatively algebraically closed in `K₀`
containing a nonconstant `b ∉ k`, and `B` and `B.comap σ.symm` are algebraically dependent over
`k`, then `B.map σ.toAlgHom ≤ B` (`σ B ⊂ B`). -/
theorem rel_alg_closed_dep_shift_sub {k K₀ : Type*} [Field k] [IsAlgClosed k]
    [Field K₀] [Algebra k K₀] (σ : K₀ ≃ₐ[k] K₀)
    (B : IntermediateField k K₀)
    (hB_closed : ∀ x : K₀, IsAlgebraic B x → x ∈ B)
    {b b' : K₀} (hbB : b ∈ B) (hb'_mem : b' ∈ B.comap σ.symm.toAlgHom)
    (hb_not : b ∉ (⊥ : IntermediateField k K₀)) (hb'_not : b' ∉ (⊥ : IntermediateField k K₀))
    (hB_gen : ∀ x ∈ B, IsAlgebraic (Algebra.adjoin k ({b} : Set K₀)) x)
    (hB'_gen : ∀ x ∈ B.comap σ.symm.toAlgHom, IsAlgebraic (Algebra.adjoin k ({b'} : Set K₀)) x)
    {P : Polynomial (Polynomial k)} (hP0 : P ≠ 0)
    (hP : P.eval₂ (Polynomial.eval₂RingHom (algebraMap k K₀) b) b' = 0) :
    B.map σ.toAlgHom ≤ B := by
  let C : IntermediateField k K₀ := B.comap σ.symm.toAlgHom
  let fCB : C →ₐ[k] B :=
    { toFun := fun c => ⟨σ.symm c.1, c.2⟩
      map_one' := Subtype.ext (map_one σ.symm)
      map_mul' := fun _ _ => Subtype.ext (map_mul σ.symm _ _)
      map_zero' := Subtype.ext (map_zero σ.symm)
      map_add' := fun _ _ => Subtype.ext (map_add σ.symm _ _)
      commutes' := fun r => Subtype.ext (σ.symm.commutes r) }
  have hC_closed : ∀ x : K₀, IsAlgebraic C x → x ∈ C := fun x hx => by
    obtain ⟨Q, hQ0, hQx⟩ := hx
    have hQB_ne : Q.map fCB.toRingHom ≠ 0 := fun h0 => hQ0 (by
      rw [← Polynomial.map_zero fCB.toRingHom] at h0
      exact Polynomial.map_injective fCB.toRingHom fCB.injective h0)
    refine hB_closed (σ.symm x) ⟨Q.map fCB.toRingHom, hQB_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap B K₀).comp fCB.toRingHom = σ.symm.toRingHom.comp (algebraMap C K₀) := by
      ext c; rfl
    rw [Polynomial.aeval_def] at hQx
    have h1 := congrArg σ.symm.toRingHom hQx
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hcomp2 : σ.symm.toRingHom.comp (algebraMap C K₀) =
        (algebraMap B K₀).comp fCB.toRingHom := by
      ext c; rfl
    rw [hcomp2] at h1
    exact h1
  have heq : B = C := rel_alg_closed_eq_of_dep B C hB_closed hC_closed hbB hb'_mem
    (transcendental_of_isAlgClosed_of_not_mem hb_not)
    (transcendental_of_isAlgClosed_of_not_mem hb'_not)
    hB_gen hB'_gen hP0 hP
  intro y hy
  obtain ⟨x, hxB, rfl⟩ := hy
  have hxC : σ x ∈ C := by
    change σ.symm (σ x) ∈ B
    rw [σ.symm_apply_apply]
    exact hxB
  rwa [← heq] at hxC

/-- K3/Enriques bounded automorphism group excludes unbounded `|G_n| ≥ δ^n`
(`main.tex`, lines 3316–3318). -/
theorem k3_enriques_excludes_unbounded {δ C_K3 : ℕ} (hδ : 1 < δ)
    {G_card : ℕ → ℕ} (hge : ∀ n, δ ^ n ≤ G_card n)
    (hbd : ∀ n, G_card n ≤ C_K3) : False := by
  have h1 : C_K3 < δ ^ (C_K3 + 1) := lt_of_le_of_lt (Nat.le_succ C_K3) (Nat.lt_pow_self hδ)
  have h2 : δ ^ (C_K3 + 1) ≤ C_K3 := (hge (C_K3 + 1)).trans (hbd (C_K3 + 1))
  omega

/-- **`lem:jordan` (`main.tex`, lines 3289–3322)**:
given a sequence of finite Galois groups `G n`, surface classification for `W_n` (splitting into
curve-fibration, K3/Enriques, abelian, or rational models), exclusion of curve-fibration models
via `rel_alg_closed_dep_shift_sub` + `prop:fibration`, exclusion of infinitely many K3/Enriques
models via `|Aut| ≤ C_K3`, and abelian-subgroup index bounds `≤ C_ab` (for abelian surfaces) and
`≤ C_Cr` (for rational surfaces): there exists `J : ℕ` such that for every `N : ℕ` there is
`n ≥ N` whose `G n` has an abelian subgroup of index at most `J`. -/
theorem lem_jordan {C_ab C_Cr : ℕ}
    (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {HasCurve HasK3 IsAb IsRat : ℕ → Prop}
    (hclass : ∀ n, HasCurve n ∨ HasK3 n ∨ IsAb n ∨ IsRat n)
    (hno_curve : ∀ n, ¬ HasCurve n)
    (hno_k3 : ∀ N : ℕ, ∃ n ≥ N, HasK3 n → False)
    (h_ab : ∀ n, IsAb n → ∃ A : Subgroup (G n), (∀ a b : A, a * b = b * a) ∧ A.index ≤ C_ab)
    (h_cr : ∀ n, IsRat n → ∃ A : Subgroup (G n), (∀ a b : A, a * b = b * a) ∧ A.index ≤ C_Cr) :
    ∃ J : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      ∃ A : Subgroup (G n), (∀ a b : A, a * b = b * a) ∧ A.index ≤ J := by
  refine ⟨max C_ab C_Cr, fun N => ?_⟩
  obtain ⟨n, hnN, hn_not_k3⟩ := hno_k3 N
  refine ⟨n, hnN, ?_⟩
  rcases hclass n with hc | hk | ha | hr
  · exact absurd hc (hno_curve n)
  · exact absurd hk (hn_not_k3)
  · obtain ⟨A, hAab, hAidx⟩ := h_ab n ha
    exact ⟨A, hAab, hAidx.trans (le_max_left _ _)⟩
  · obtain ⟨A, hAab, hAidx⟩ := h_cr n hr
    exact ⟨A, hAab, hAidx.trans (le_max_right _ _)⟩

end Jordan

/-! ### Part 2: Profinite inverse limit, stabilizer chain, and `|G_l| ≤ J δ^l` -/

section ProfiniteStabilization

/-- Pigeonhole lemma: any infinite set mapped into a finite type has an infinite fiber. -/
private theorem exists_infinite_fiber_of_finite {α β : Type*} [Finite β] {S : Set α}
    (hS : S.Infinite) (f : α → β) :
    ∃ b : β, {a ∈ S | f a = b}.Infinite := by
  by_contra h
  push Not at h
  have hfin : (Set.univ : Set β).Finite := Set.toFinite _
  have hsub : S ⊆ ⋃ b ∈ (Set.univ : Set β), {a ∈ S | f a = b} := fun a ha =>
    Set.mem_biUnion (Set.mem_univ (f a)) ⟨ha, rfl⟩
  exact hS ((hfin.biUnion fun b _ => h b).subset hsub)

/-- Any antitone sequence of subsets of a finite type stabilizes. -/
private theorem exists_stabilizer_of_finite_antitone {α : Type*} [Finite α]
    (T : ℕ → Set α) (hanti : ∀ n, T (n + 1) ⊆ T n) :
    ∃ K : ℕ, ∀ k ≥ K, T k = T K := by
  have hanti_le : ∀ a b : ℕ, a ≤ b → T b ⊆ T a := by
    intro a b h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact Subset.rfl
    | succ d ih => exact (hanti (a + d)).trans ih
  have hex : ∃ K : ℕ, ∀ n ≥ K, ¬ T (n + 1) ⊂ T n := by
    by_contra hall
    push Not at hall
    have hall' : ∀ n : ℕ, ∃ m ≥ n, T (m + 1) ⊂ T m := fun n => by
      obtain ⟨m, hm, hsub⟩ := hall n
      exact ⟨m, hm, hsub⟩
    let seq : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hall' prev) + 1)
    have hseq_sub : ∀ k, T (seq (k + 1)) ⊂ T (seq k) := fun k => by
      have hspec := Classical.choose_spec (hall' (seq k))
      have hle : T (Classical.choose (hall' (seq k))) ⊆ T (seq k) :=
        hanti_le (seq k) _ hspec.1
      exact ⟨hspec.2.1.trans hle, fun hsub => hspec.2.2 (hle.trans hsub)⟩
    let f : ℕ → Set α := fun k => T (seq k)
    have hcard_lt : ∀ k, Nat.card (f (k + 1)) < Nat.card (f k) := fun k => by
      have : Finite (f k) := Subtype.finite
      have hlt := Set.ncard_lt_ncard (hseq_sub k) (Set.toFinite (f k))
      rw [Set.ncard_def, Set.ncard_def] at hlt
      exact hlt
    have hlin : ∀ k, Nat.card (f k) + k ≤ Nat.card (f 0) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := hcard_lt k
        omega
    have hbig := hlin (Nat.card (f 0) + 1)
    omega
  obtain ⟨K, hK⟩ := hex
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => rfl
  | succ d ih =>
    have hsub1 : T (K + (d + 1)) ⊆ T (K + d) := hanti (K + d)
    have hnot : ¬ T (K + d + 1) ⊂ T (K + d) := hK (K + d) (by omega)
    have hsub2 : T (K + d) ⊆ T (K + d + 1) := fun y hy => by
      by_contra hny
      exact hnot ⟨hsub1, fun h => hny (h hy)⟩
    exact Set.Subset.antisymm (hsub1.trans (le_of_eq ih)) (by rw [← ih]; exact hsub2)

/-- A countable inverse system of finite groups `G_n` with surjective transition homomorphisms
`π n : G (n + 1) →* G n`. -/
structure ProfiniteInvSystem where
  G : ℕ → Type
  [grp : ∀ n, Group (G n)]
  [fin : ∀ n, Fintype (G n)]
  π : ∀ n, G (n + 1) →* G n
  π_surj : ∀ n, Function.Surjective (π n)

attribute [instance] ProfiniteInvSystem.grp ProfiniteInvSystem.fin

namespace ProfiniteInvSystem

variable (S : ProfiniteInvSystem)

/-- Canonical group isomorphism `S.G a ≃* S.G b` from an equality `a = b`. -/
def castMulEquiv (S : ProfiniteInvSystem) {a b : ℕ} (h : a = b) : S.G a ≃* S.G b := by
  subst h; exact MulEquiv.refl _

def castHom (S : ProfiniteInvSystem) {a b : ℕ} (h : a = b) : S.G a →* S.G b :=
  (S.castMulEquiv h).toMonoidHom

theorem castHom_rfl {a : ℕ} (x : S.G a) : S.castHom rfl x = x := rfl

theorem castHom_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : S.G a) :
    S.castHom h2 (S.castHom h1 x) = S.castHom (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem π_castHom {a b : ℕ} (h : a = b) (x : S.G (a + 1)) :
    S.π b (S.castHom (congrArg Nat.succ h) x) = S.castHom h (S.π a x) := by
  subst h; rfl

/-- Transition homomorphism `G n →* G m` for `m ≤ n`, defined by recursion on `n`. -/
def compProj (S : ProfiniteInvSystem) {m : ℕ} : ∀ {n : ℕ}, m ≤ n → (S.G n →* S.G m)
  | 0, h => S.castHom (Nat.eq_zero_of_le_zero h).symm
  | n + 1, h =>
    if hmn : m = n + 1 then
      S.castHom hmn.symm
    else
      (S.compProj (n := n) (by omega)).comp (S.π n)

theorem compProj_refl (m : ℕ) (x : S.G m) : S.compProj (le_refl m) x = x := by
  cases m with
  | zero => exact S.castHom_rfl x
  | succ n =>
    dsimp only [compProj]
    rw [dite_eq_left rfl]
    exact S.castHom_rfl x

theorem compProj_step {m n : ℕ} (h : m ≤ n) (x : S.G (n + 1)) :
    S.compProj (Nat.le_succ_of_le h) x = S.compProj h (S.π n x) := by
  have hne : m ≠ n + 1 := by omega
  simp [compProj, hne]

theorem compProj_trans {m k n : ℕ} (h1 : m ≤ k) (h2 : k ≤ n) (x : S.G n) :
    S.compProj (h1.trans h2) x = S.compProj h1 (S.compProj h2 x) := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h2
    subst hk
    rw [S.compProj_refl]
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn
      rw [S.compProj_refl]
    · have hk : k ≤ n := by omega
      rw [S.compProj_step (h1.trans hk) x, S.compProj_step hk x, ih hk]

/-- The inverse limit `Lim` of `S` as a subgroup of `∀ n, S.G n`. -/
def LimSubgroup : Subgroup (∀ n, S.G n) where
  carrier := {g | ∀ n, S.π n (g (n + 1)) = g n}
  mul_mem' := fun {a b} ha hb n => by simp [map_mul, ha n, hb n]
  one_mem' := fun n => by simp
  inv_mem' := fun {a} ha n => by simp [map_inv, ha n]

/-- Every element `x ∈ S.G n` lifts to a compatible thread `g ∈ S.LimSubgroup` with `g n = x`. -/
theorem exists_lift (n : ℕ) (x : S.G n) :
    ∃ g : ∀ m, S.G m, g ∈ S.LimSubgroup ∧ g n = x := by
  let up : ∀ k : ℕ, S.G (n + k) := Nat.rec x (fun k prev => Classical.choose (S.π_surj (n + k) prev))
  have hup_spec : ∀ k : ℕ, S.π (n + k) (up (k + 1)) = up k := fun k =>
    Classical.choose_spec (S.π_surj (n + k) (up k))
  have hcomp_π : ∀ {a b : ℕ} (h : a < b) (y : S.G b),
      S.π a (S.compProj (show a + 1 ≤ b by omega) y) = S.compProj (le_of_lt h) y := by
    intro a b h y
    have haux : ∀ (d : ℕ) (y' : S.G (a + 1 + d)),
        S.π a (S.compProj (show a + 1 ≤ a + 1 + d by omega) y') =
        S.compProj (show a ≤ a + 1 + d by omega) y' := fun d => by
      induction d with
      | zero =>
        intro y'
        have h1 := S.compProj_step (le_refl a) y'
        rw [S.compProj_refl] at h1
        rw [S.compProj_refl]
        exact h1.symm
      | succ d ih =>
        intro y'
        rw [S.compProj_step (show a + 1 ≤ a + 1 + d by omega) y', ih (S.π (a + 1 + d) y')]
        have htrans := S.compProj_trans (show a ≤ a + 1 + d by omega)
          (show a + 1 + d ≤ a + 1 + (d + 1) by omega) y'
        have hstep2 : S.compProj (show a + 1 + d ≤ a + 1 + (d + 1) by omega) y' =
            S.π (a + 1 + d) y' := by
          have := S.compProj_step (le_refl (a + 1 + d)) y'
          rwa [S.compProj_refl] at this
        rw [hstep2] at htrans
        exact htrans.symm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
    subst hd
    exact haux d y
  let g : ∀ m, S.G m := fun m =>
    if h : n ≤ m then
      S.castHom (a := n + (m - n)) (b := m) (Nat.add_sub_of_le h) (up (m - n))
    else
      S.compProj (le_of_lt (Nat.lt_of_not_ge h)) x
  have hg_mem : g ∈ S.LimSubgroup := fun m => by
    dsimp only [g]
    by_cases h : n ≤ m
    · have h1 : n ≤ m + 1 := by omega
      rw [dite_eq_left h1, dite_eq_left h]
      have hcast : S.castHom (a := n + (m + 1 - n)) (b := m + 1) (Nat.add_sub_of_le h1)
          (up (m + 1 - n)) =
          S.castHom (a := (n + (m - n)) + 1) (b := m + 1)
            (congrArg Nat.succ (Nat.add_sub_of_le h)) (up ((m - n) + 1)) := by
        have h1' : ∀ (a b : ℕ) (hab : a = b) (hA : n + a = m + 1) (hB : n + b = m + 1),
            S.castHom hA (up a) = S.castHom hB (up b) := fun a b hab hA hB => by subst hab; rfl
        rw [h1' (m + 1 - n) ((m - n) + 1) (by omega)]
      rw [hcast, S.π_castHom (Nat.add_sub_of_le h) (up ((m - n) + 1)), hup_spec (m - n)]
    · rw [dite_eq_right h]
      by_cases h1 : n ≤ m + 1
      · rw [dite_eq_left h1]
        have hmn : n = m + 1 := by omega
        have hcast_eq : S.castHom (a := n + (m + 1 - n)) (b := m + 1) (Nat.add_sub_of_le h1)
            (up (m + 1 - n)) = S.castHom hmn x := by
          have haux : ∀ (k : ℕ) (hk : k = 0),
              S.castHom (a := n + k) (b := m + 1) (by omega) (up k) = S.castHom hmn x := by
            intro k hk; subst hk; rfl
          exact haux (m + 1 - n) (by omega)
        rw [hcast_eq]
        cases hmn
        have hstep := S.compProj_step (le_refl m) x
        rw [S.compProj_refl] at hstep
        exact hstep.symm
      · rw [dite_eq_right h1]
        exact hcomp_π (Nat.lt_of_not_ge h) x
  have hg_n : g n = x := by
    dsimp only [g]
    rw [dite_eq_left (le_refl n)]
    have haux : ∀ (k : ℕ) (hk : k = 0) (hadd : n + k = n),
        S.castHom hadd (up k) = x := by
      intro k hk hadd; subst hk; rfl
    exact haux (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (le_refl n))
  exact ⟨g, hg_mem, hg_n⟩

/-- **Cantor diagonalization to a compatible closed abelian subgroup `A ≤ G_lim` of index `≤ J`
(`main.tex`, lines 3341–3345)**:
if along a strictly increasing subsequence `idx : ℕ → ℕ`, each `G (idx k)` has an abelian subgroup
`A_k` of index `≤ J`, then the inverse limit `S.LimSubgroup` contains an abelian subgroup `A_lim`
of index at most `J` whose level projections `A_n ≤ S.G n` are compatible (`(A_(n+1)).map (S.π n) = A_n`)
and satisfy `A_n.index ≤ J`. -/
theorem profinite_abelian_subgroup_of_bounded_jordan {J : ℕ}
    (idx : ℕ → ℕ) (hidx : StrictMono idx)
    (hJ : ∀ k : ℕ, ∃ A : Subgroup (S.G (idx k)),
      (∀ a b : A, a * b = b * a) ∧ A.index ≤ J ∧ A.index ≠ 0) :
    ∃ (A_seq : ∀ n, Subgroup (S.G n)) (A_lim : Subgroup S.LimSubgroup),
      (∀ n, (∀ a b : A_seq n, a * b = b * a) ∧ (A_seq n).index ≤ J) ∧
      (∀ n, (A_seq (n + 1)).map (S.π n) = A_seq n) ∧
      (∀ g : S.LimSubgroup, g ∈ A_lim ↔ ∀ n, g.1 n ∈ A_seq n) ∧
      (∀ a b : A_lim, a * b = b * a) ∧
      A_lim.index ≤ J := by
  choose A_k hA_k_ab hA_k_idx hA_k_fin using hJ
  let B : ℕ → ∀ n, Subgroup (S.G n) := fun k n =>
    if h : n ≤ idx k then (A_k k).map (S.compProj h) else ⊤
  have hB_ab : ∀ k n (h : n ≤ idx k), ∀ a b : B k n, a * b = b * a := fun k n h a b => by
    have hsub : B k n = (A_k k).map (S.compProj h) := dite_eq_left h
    have hcomm : ∀ x y : (A_k k).map (S.compProj h), x * y = y * x := fun x y => by
      obtain ⟨u, hu, hu_eq⟩ := Subgroup.mem_map.mp x.2
      obtain ⟨v, hv, hv_eq⟩ := Subgroup.mem_map.mp y.2
      apply Subtype.ext
      change (x.1) * (y.1) = (y.1) * (x.1)
      have hab : u * v = v * u := congrArg Subtype.val (hA_k_ab k ⟨u, hu⟩ ⟨v, hv⟩)
      rw [← hu_eq, ← hv_eq, ← map_mul, ← map_mul, hab]
    revert a b
    rw [hsub]
    exact hcomm
  have hindex_map_le : ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] (H : Subgroup G₁) (f : G₁ →* G₂),
      Function.Surjective f → H.index ≠ 0 → (H.map f).index ≤ H.index := fun {G₁ G₂} _ _ H f hf_surj hH0 => by
    have : Subgroup.FiniteIndex H := ⟨hH0⟩
    have : Finite (G₁ ⧸ H) := inferInstance
    let φ : (G₁ ⧸ H) → (G₂ ⧸ H.map f) :=
      Quotient.lift (fun x : G₁ => QuotientGroup.mk (f x)) (fun x y hxy =>
        QuotientGroup.eq.mpr ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy, by rw [map_mul, map_inv]⟩)
    have hφ_surj : Function.Surjective φ := fun y => by
      obtain ⟨z, rfl⟩ := Quotient.exists_rep y
      obtain ⟨w, rfl⟩ := hf_surj z
      exact ⟨QuotientGroup.mk w, rfl⟩
    have : Finite (G₂ ⧸ H.map f) := Finite.of_surjective φ hφ_surj
    have : Fintype (G₁ ⧸ H) := Fintype.ofFinite _
    have : Fintype (G₂ ⧸ H.map f) := Fintype.ofFinite _
    have hcard : Nat.card (G₂ ⧸ H.map f) ≤ Nat.card (G₁ ⧸ H) :=
      Nat.card_le_card_of_surjective φ hφ_surj
    simpa only [Subgroup.index] using hcard
  have hcompProj_surj : ∀ {m n : ℕ} (h : m ≤ n), Function.Surjective (S.compProj h) := by
    intro m n
    induction n with
    | zero =>
      intro h x
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      exact ⟨x, S.castHom_rfl x⟩
    | succ k ih =>
      intro h x
      by_cases hmk : m = k + 1
      · subst hmk
        exact ⟨x, S.compProj_refl (k + 1) x⟩
      · obtain ⟨y, hy⟩ := ih (by omega) x
        obtain ⟨z, hz⟩ := S.π_surj k y
        refine ⟨z, ?_⟩
        rw [S.compProj_step (show m ≤ k by omega) z, hz, hy]
  have hB_idx : ∀ k n (h : n ≤ idx k), (B k n).index ≤ J := fun k n h => by
    dsimp only [B]
    rw [dite_eq_left h]
    exact (hindex_map_le (A_k k) (S.compProj h) (hcompProj_surj h) (hA_k_fin k)).trans (hA_k_idx k)
  have hπ_compProj : ∀ {a b : ℕ} (h : a + 1 ≤ b) (u : S.G b),
      S.π a (S.compProj h u) = S.compProj (by omega : a ≤ b) u := by
    intro a b
    induction b with
    | zero => intro h; omega
    | succ c ih =>
      intro h u
      by_cases hac : a = c
      · subst hac
        have hstep := S.compProj_step (le_refl a) u
        rw [S.compProj_refl] at hstep
        rw [S.compProj_refl, hstep]
      · have hstep : S.compProj (show a + 1 ≤ c + 1 by omega) u =
            S.compProj (show a + 1 ≤ c by omega) (S.π c u) :=
          S.compProj_step (show a + 1 ≤ c by omega) u
        rw [hstep, ih (by omega) (S.π c u)]
        exact (S.compProj_step (show a ≤ c by omega) u).symm
  have hB_compat : ∀ k n (h : n + 1 ≤ idx k), (B k (n + 1)).map (S.π n) = B k n := by
    intro k n h
    dsimp only [B]
    rw [dite_eq_left h, dite_eq_left (by omega : n ≤ idx k)]
    ext x
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (hπ_compProj h u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨S.compProj h u, ⟨u, hu, rfl⟩, hπ_compProj h u⟩
  let StepProp (n : ℕ) (A_prev : ∀ m < n, Subgroup (S.G m)) (T : Set ℕ) : Prop :=
    T.Infinite ∧
    (∀ m (hm : m < n), (∀ a b : A_prev m hm, a * b = b * a) ∧ (A_prev m hm).index ≤ J) ∧
    (∀ m (hm : m + 1 < n), (A_prev (m + 1) hm).map (S.π m) = A_prev m (by omega)) ∧
    (∀ k ∈ T, n ≤ idx k ∧ ∀ m (hm : m < n), B k m = A_prev m hm)
  let buildState : ∀ n : ℕ, {p : (∀ m < n, Subgroup (S.G m)) × Set ℕ // StepProp n p.1 p.2} := Nat.rec
    ⟨(fun (m : ℕ) (hm : m < 0) => absurd hm (Nat.not_lt_zero m), {k : ℕ | 1 ≤ idx k}), by
      refine ⟨?_, fun (m : ℕ) (hm : m < 0) => absurd hm (Nat.not_lt_zero m),
        fun (m : ℕ) (hm : m + 1 < 0) => absurd hm (by omega),
        fun k hk => ⟨Nat.zero_le _, fun (m : ℕ) (hm : m < 0) => absurd hm (Nat.not_lt_zero m)⟩⟩
      have hfin : {k : ℕ | ¬ (1 ≤ idx k)}.Finite := by
        refine Set.Finite.subset (Set.finite_Iio 1) fun k hk => ?_
        change k < 1
        have hk' : idx k < 1 := Nat.lt_of_not_ge (Set.mem_ofPred_eq.mp hk)
        have hkle : k ≤ idx k := hidx.id_le k
        omega
      have hdiff : (Set.univ \ {k : ℕ | ¬ (1 ≤ idx k)}).Infinite := Set.infinite_univ.sdiff hfin
      exact hdiff.mono fun k hk => not_not.mp hk.2⟩
    (fun n prev =>
      let A_prev := prev.1.1
      let T_prev := prev.1.2
      let hprev : StepProp n A_prev T_prev := prev.2
      let T_next : Set ℕ := {k ∈ T_prev | n + 1 ≤ idx k}
      have hT_next_inf : T_next.Infinite := by
        have hfin : {k : ℕ | ¬ (n + 1 ≤ idx k)}.Finite := by
          refine Set.Finite.subset (Set.finite_Iio (n + 1)) fun k hk => ?_
          change k < n + 1
          have hk' : idx k < n + 1 := Nat.lt_of_not_ge (Set.mem_ofPred_eq.mp hk)
          have hkle : k ≤ idx k := hidx.id_le k
          omega
        exact (hprev.1.sdiff hfin).mono fun k hk => ⟨hk.1, not_not.mp hk.2⟩
      let hfin_sub : Finite (Subgroup (S.G (n + 1))) :=
        Finite.of_injective (fun H : Subgroup (S.G (n + 1)) => (H : Set (S.G (n + 1))))
          SetLike.coe_injective
      let hA_next_ex := exists_infinite_fiber_of_finite hT_next_inf (fun k => B k (n + 1))
      let A_next : Subgroup (S.G (n + 1)) := Classical.choose hA_next_ex
      let hA_next_inf : {k ∈ T_next | B k (n + 1) = A_next}.Infinite :=
        Classical.choose_spec hA_next_ex
      let hk₁_ex := hA_next_inf.nonempty
      let k₁ : ℕ := Classical.choose hk₁_ex
      let hk₁ : k₁ ∈ {k ∈ T_next | B k (n + 1) = A_next} := Classical.choose_spec hk₁_ex
      have hk₁_ge : n + 1 ≤ idx k₁ := hk₁.1.2
      have hA_next_eq : A_next = B k₁ (n + 1) := hk₁.2.symm
      have hA_next_n_eq : A_next.map (S.π n) = B k₁ n := by
        rw [hA_next_eq, hB_compat k₁ n hk₁_ge]
      let A_next_n : Subgroup (S.G n) := A_next.map (S.π n)
      let A_new : ∀ m < n + 1, Subgroup (S.G m) := fun m hm =>
        (if h : m < n then A_prev m h else (by
          have hmn : m = n := by omega
          exact (show Subgroup (S.G n) from A_next_n) |> fun X => hmn.symm ▸ X : Subgroup (S.G m)))
      ⟨(A_new, {k ∈ T_next | B k (n + 1) = A_next}), by
        refine ⟨hA_next_inf, ?_, ?_, ?_⟩
        · intro m hm
          change (∀ a b : A_new m hm, a * b = b * a) ∧ (A_new m hm).index ≤ J
          by_cases h : m < n
          · have heq : A_new m hm = A_prev m h := dite_eq_left h
            rw [heq]; exact hprev.2.1 m h
          · have hmn : m = n := by omega
            have hn_le : n ≤ idx k₁ := Nat.le_of_succ_le hk₁_ge
            subst m
            have h1 : A_new n hm = B k₁ n :=
              (dite_eq_right (Nat.lt_irrefl n)).trans hA_next_n_eq
            rw [h1]
            exact ⟨hB_ab k₁ n hn_le, hB_idx k₁ n hn_le⟩
        · intro m hm
          change (A_new (m + 1) hm).map (S.π m) = A_new m (by omega)
          by_cases hm1 : m + 1 < n
          · have hm2 : m < n := by omega
            have h1 : A_new (m + 1) hm = A_prev (m + 1) hm1 := dite_eq_left hm1
            have h2 : A_new m (by omega) = A_prev m hm2 := dite_eq_left hm2
            rw [h1, h2]
            exact hprev.2.2.1 m hm1
          · have hmn : m + 1 = n := by omega
            have hk₁_m : m + 1 ≤ idx k₁ := by omega
            have h1 : A_new (m + 1) hm = B k₁ (m + 1) := by
              have haux : ∀ (k : ℕ) (hk : k = n) (hk_lt : k < n + 1), A_new k hk_lt = B k₁ k := by
                rintro _ rfl _
                dsimp only [A_new]
                rw [dite_eq_right (Nat.lt_irrefl _)]
                exact hA_next_n_eq
              exact haux (m + 1) hmn hm
            have h2 : A_new m (by omega) = B k₁ m := by
              dsimp only [A_new]
              rw [dite_eq_left (by omega : m < n)]
              exact ((hprev.2.2.2 k₁ hk₁.1.1).2 m (by omega)).symm
            rw [h1, h2]
            exact hB_compat k₁ m hk₁_m
        · intro k hk
          refine ⟨hk.1.2, fun m hm => ?_⟩
          change B k m = A_new m hm
          by_cases h : m < n
          · have heq : A_new m hm = A_prev m h := dite_eq_left h
            rw [heq]; exact (hprev.2.2.2 k hk.1.1).2 m h
          · have hmn : m = n := by omega
            subst m
            have heq : A_new n hm = A_next_n := dite_eq_right (Nat.lt_irrefl n)
            rw [heq, ← hB_compat k n hk.1.2, hk.2]⟩)
  let A_s : ∀ n, Subgroup (S.G n) := fun n => (buildState (n + 1)).1.1 n (Nat.lt_succ_self n)
  have hA_s_eq_prev : ∀ n m (hm : m < n),
      (buildState (n + 1)).1.1 m (by omega) = (buildState n).1.1 m hm := by
    intro n m hm
    change (if h : m < n then (buildState n).1.1 m h else _) = (buildState n).1.1 m hm
    exact dite_eq_left hm
  have hA_s_prop : ∀ n, (∀ a b : A_s n, a * b = b * a) ∧ (A_s n).index ≤ J := fun n =>
    (buildState (n + 1)).2.2.1 n (Nat.lt_succ_self n)
  have hA_s_compat : ∀ n, (A_s (n + 1)).map (S.π n) = A_s n := fun n => by
    have h1 := (buildState (n + 2)).2.2.2.1 n (by omega)
    change (A_s (n + 1)).map (S.π n) = (buildState (n + 2)).1.1 n (by omega) at h1
    rw [hA_s_eq_prev (n + 1) n (Nat.lt_succ_self n)] at h1
    exact h1
  let A_lim : Subgroup S.LimSubgroup :=
    { carrier := {g | ∀ n, g.1 n ∈ A_s n}
      mul_mem' := fun {a b} ha hb n => (A_s n).mul_mem (ha n) (hb n)
      one_mem' := fun n => (A_s n).one_mem
      inv_mem' := fun {a} ha n => (A_s n).inv_mem (ha n) }
  refine ⟨A_s, A_lim, hA_s_prop, hA_s_compat, fun _ => Iff.rfl, ?_, ?_⟩
  · intro a b
    ext n
    exact congrArg Subtype.val ((hA_s_prop n).1 ⟨a.1.1 n, a.2 n⟩ ⟨b.1.1 n, b.2 n⟩)
  · 
    by_contra hgt
    push Not at hgt
    have hJ_lt : J + 1 ≤ A_lim.index := hgt
    rw [Subgroup.index] at hJ_lt
    have hex_emb : Nonempty (Fin (J + 1) ↪ (S.LimSubgroup ⧸ A_lim)) := by
      by_cases hfin : Finite (S.LimSubgroup ⧸ A_lim)
      · have : Fintype (S.LimSubgroup ⧸ A_lim) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at hJ_lt
        let e := (Fintype.equivFin (S.LimSubgroup ⧸ A_lim)).symm
        exact ⟨⟨fun i => e (Fin.castLE hJ_lt i), fun i j hij => by
          have h1 : Fin.castLE hJ_lt i = Fin.castLE hJ_lt j := e.injective hij
          exact Fin.ext (by simpa using congrArg Fin.val h1)⟩⟩
      · have hinf : Infinite (S.LimSubgroup ⧸ A_lim) := not_finite_iff_infinite.mp hfin
        let emb : ℕ ↪ (S.LimSubgroup ⧸ A_lim) := Infinite.natEmbedding _
        exact ⟨⟨fun i => emb i.1, fun i j hij => Fin.ext (emb.injective hij)⟩⟩
    obtain ⟨emb⟩ := hex_emb
    let rep : Fin (J + 1) → S.LimSubgroup := fun i => Quotient.out (emb i)
    have hrep_ne : ∀ i j : Fin (J + 1), i ≠ j → (rep j)⁻¹ * rep i ∉ A_lim := fun i j hij hmem => by
      have hq : QuotientGroup.mk (rep i) = QuotientGroup.mk (rep j) :=
        QuotientGroup.eq.mpr (by
          have hinv := A_lim.inv_mem hmem
          rw [mul_inv_rev, inv_inv] at hinv
          exact hinv)
      have hemb : emb i = emb j := by
        have h1 : QuotientGroup.mk (rep i) = emb i := Quotient.out_eq (emb i)
        have h2 : QuotientGroup.mk (rep j) = emb j := Quotient.out_eq (emb j)
        rw [← h1, ← h2, hq]
      exact hij (emb.injective hemb)
    let tildeA : ℕ → Subgroup S.LimSubgroup := fun n =>
      { carrier := {g | g.1 n ∈ A_s n}
        mul_mem' := fun {a b} ha hb => (A_s n).mul_mem ha hb
        one_mem' := (A_s n).one_mem
        inv_mem' := fun {a} ha => (A_s n).inv_mem ha }
    have htildeA_anti : ∀ n, tildeA (n + 1) ≤ tildeA n := fun n g hg => by
      change g.1 n ∈ A_s n
      rw [← hA_s_compat n]
      exact ⟨g.1 (n + 1), hg, g.2 n⟩
    have htildeA_down : ∀ {m n} (h : m ≤ n), tildeA n ≤ tildeA m := fun {m n} h => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      clear h
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact (htildeA_anti (m + d)).trans ih
    have htildeA_idx : ∀ n, (tildeA n).index ≤ J := fun n => by
      let evaln : S.LimSubgroup →* S.G n :=
        { toFun := fun g => g.1 n, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hevaln_surj : Function.Surjective evaln := fun x => by
        obtain ⟨g, hg, hgn⟩ := S.exists_lift n x
        exact ⟨⟨g, hg⟩, hgn⟩
      let sec : S.G n → S.LimSubgroup := fun x => Classical.choose (hevaln_surj x)
      have hsec : ∀ x, evaln (sec x) = x := fun x => Classical.choose_spec (hevaln_surj x)
      let ψ : (S.G n ⧸ A_s n) → (S.LimSubgroup ⧸ tildeA n) :=
        Quotient.lift (fun x => QuotientGroup.mk (sec x)) (fun x y hxy =>
          QuotientGroup.eq.mpr (by
            change evaln ((sec x)⁻¹ * sec y) ∈ A_s n
            rw [map_mul, map_inv, hsec x, hsec y]
            exact QuotientGroup.leftRel_apply.mp hxy))
      have hψ_surj : Function.Surjective ψ := fun y => by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep y
        refine ⟨QuotientGroup.mk (evaln g), QuotientGroup.eq.mpr ?_⟩
        change evaln ((sec (evaln g))⁻¹ * g) ∈ A_s n
        rw [map_mul, map_inv, hsec (evaln g), inv_mul_cancel]
        exact (A_s n).one_mem
      have hfin_t : Finite (S.LimSubgroup ⧸ tildeA n) := Finite.of_surjective ψ hψ_surj
      have : Finite (S.LimSubgroup ⧸ tildeA n) := hfin_t
      let φ : (S.LimSubgroup ⧸ tildeA n) → (S.G n ⧸ A_s n) :=
        Quotient.lift (fun g => QuotientGroup.mk (evaln g)) (fun x y hxy =>
          QuotientGroup.eq.mpr (by
            have hmem : x⁻¹ * y ∈ tildeA n :=
              QuotientGroup.leftRel_apply.mp (show QuotientGroup.leftRel (tildeA n) x y from hxy)
            exact hmem))
      have hφ_surj : Function.Surjective φ := fun y => by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep y
        obtain ⟨g, rfl⟩ := hevaln_surj z
        exact ⟨QuotientGroup.mk g, rfl⟩
      have : Finite (S.G n ⧸ A_s n) := Finite.of_surjective φ hφ_surj
      have hcard_eq : Nat.card (S.G n ⧸ A_s n) = Nat.card (S.LimSubgroup ⧸ tildeA n) :=
        le_antisymm (Nat.card_le_card_of_surjective φ hφ_surj) (Nat.card_le_card_of_surjective ψ hψ_surj)
      rw [Subgroup.index, ← hcard_eq, ← Subgroup.index]
      exact (hA_s_prop n).2
    classical
    let pairSet : ℕ → Set (Fin (J + 1) × Fin (J + 1)) := fun n =>
      {p | (rep p.2)⁻¹ * rep p.1 ∈ tildeA n}
    have hpair_anti : ∀ n, pairSet (n + 1) ⊆ pairSet n := fun n p hp =>
      htildeA_anti n hp
    obtain ⟨N, hN⟩ := exists_stabilizer_of_finite_antitone pairSet hpair_anti
    let toQN : Fin (J + 1) → (S.G N ⧸ A_s N) := fun i => QuotientGroup.mk ((rep i).1 N)
    have htoQN_inj : Function.Injective toQN := by
      intro i j hij
      by_contra hne
      have hrel : ((rep i).1 N)⁻¹ * (rep j).1 N ∈ A_s N := QuotientGroup.eq.mp hij
      have hmem_N : (rep i)⁻¹ * rep j ∈ tildeA N := hrel
      have hmem_n : ∀ n ≥ N, (rep i)⁻¹ * rep j ∈ tildeA n := fun n hn => by
        have h1 : (j, i) ∈ pairSet n := by
          rw [show pairSet n = pairSet N from hN n hn]
          exact hmem_N
        exact h1
      apply hrep_ne j i (Ne.symm hne)
      intro m
      change (rep i)⁻¹ * rep j ∈ tildeA m
      by_cases hm : N ≤ m
      · exact hmem_n m hm
      · exact htildeA_down (le_of_lt (Nat.lt_of_not_ge hm)) hmem_N
    have hidx_ge : J + 1 ≤ (A_s N).index := by
      rw [Subgroup.index, Nat.card_eq_fintype_card]
      have hle := Nat.card_le_card_of_injective toQN htoQN_inj
      rw [Nat.card_eq_fintype_card] at hle
      simpa [Fintype.card_fin] using hle
    have hidx_le : (A_s N).index ≤ J := (hA_s_prop N).2
    omega

end ProfiniteInvSystem

/-- **Stabilizer chain coset factorization (`main.tex`, lines 3345–3350)**:
let `G` be a group, `A : Subgroup G` a finite-index subgroup (`A.index < ∞`), and
`P : ℕ → Subgroup G` an antitone chain of subgroups (`∀ k, P (k + 1) ≤ P k`).
Then there exists `K : ℕ` such that for all `k ≥ K` and all `l : ℕ`,
`∀ p ∈ P k, ∃ b ∈ P (k + l), ∃ a ∈ P k ⊓ A, p = b * a` (i.e. `P k = (P (k + l)) * (P k ⊓ A)`). -/
theorem stabilizer_chain_coset_factorization {G : Type*} [Group G]
    (A : Subgroup G) (hA : A.index ≠ 0)
    (P : ℕ → Subgroup G) (hanti : ∀ k, P (k + 1) ≤ P k) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ l : ℕ, ∀ p ∈ P k,
      ∃ b ∈ P (k + l), ∃ a ∈ P k ⊓ A, p = b * a := by
  have : Subgroup.FiniteIndex A := ⟨hA⟩
  have : Finite (G ⧸ A) := inferInstance
  let T : ℕ → Set (G ⧸ A) := fun k => QuotientGroup.mk '' (P k : Set G)
  have hT_anti : ∀ k, T (k + 1) ⊆ T k := fun k => by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hanti k hp, rfl⟩
  obtain ⟨K, hK⟩ := exists_stabilizer_of_finite_antitone T hT_anti
  have hK_not : ∀ n ≥ K, ¬ T (n + 1) ⊂ T n := by
    intro n hn hsub
    have h1 : T (n + 1) = T K := hK (n + 1) (by omega)
    have h2 : T n = T K := hK n hn
    rw [h2, h1] at hsub
    exact hsub.ne rfl
  have hT_le : ∀ k ≥ K, ∀ d : ℕ, T (k + d) = T K := fun k hk d => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => exact hK (K + r) (Nat.le_add_right K r)
    | succ d ih =>
      have h1 : T (K + r + (d + 1)) ⊆ T (K + r + d) := by
        simpa only [Nat.add_assoc] using hT_anti (K + r + d)
      have hnot : ¬ T (K + r + d + 1) ⊂ T (K + r + d) := hK_not (K + r + d) (by omega)
      have h2 : T (K + r + d) ⊆ T (K + r + d + 1) := fun y hy => by
        by_contra hny
        exact hnot ⟨h1, fun h => hny (h hy)⟩
      exact Set.Subset.antisymm (h1.trans (le_of_eq ih)) (by rw [← ih]; exact h2)
  refine ⟨K, fun k hk l p hp => ?_⟩
  have hmem : QuotientGroup.mk p ∈ T (k + l) := by
    rw [hT_le k hk l, ← hK k hk]
    exact ⟨p, hp, rfl⟩
  obtain ⟨b, hb_mem, hbp⟩ := hmem
  have hba : b⁻¹ * p ∈ A := QuotientGroup.eq.mp hbp
  have hanti_le : P (k + l) ≤ P k := by
    clear hb_mem
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (hanti (k + l)).trans ih
  have ha_mem : b⁻¹ * p ∈ P k ⊓ A := ⟨(P k).mul_mem ((P k).inv_mem (hanti_le hb_mem)) hp, hba⟩
  exact ⟨b, hb_mem, b⁻¹ * p, ha_mem, by simp⟩

/-- **Transitive action of an abelian group is regular (`main.tex`, line 3351)**:
if an abelian group `H` acts faithfully and transitively on `α`, then every point stabilizer is
trivial (i.e. `∀ x : α, ∀ h : H, h • x = x → h = 1`). -/
theorem abelian_transitive_regular {H α : Type*} [CommGroup H] [MulAction H α]
    (hfaith : ∀ h : H, (∀ y : α, h • y = y) → h = 1)
    (htrans : ∀ x y : α, ∃ g : H, g • x = y)
    (x : α) (h : H) (hh : h • x = x) :
    h = 1 := by
  apply hfaith h
  intro y
  obtain ⟨g, rfl⟩ := htrans x y
  rw [← mul_smul, mul_comm, mul_smul, hh]

/-- **Regularity + index bound for faithful abelian transitive permutation groups
(`main.tex`, lines 3350–3356)**:
if `P` is a group with a finite-index abelian subgroup `A ≤ P` of index `≤ J`, and `P` acts
transitively on a finite nonempty set `D` of cardinality `d > 0`, with a subgroup `N ≤ P` acting
trivially on `D` such that `P = N * A` (every `p ∈ P` factors as `n * a` with `n ∈ N`, `a ∈ A`),
then the faithful permutation image `P_bar := (MulAction.toPermHom P D).range` satisfies
`Nat.card P_bar ≤ J * d`. -/
theorem profinite_level_card_le {P D : Type*} [Group P] [Fintype D] [MulAction P D]
    (htrans : ∀ x y : D, ∃ p : P, p • x = y)
    {d J : ℕ} (hd : 0 < d) (hD_card : Fintype.card D = d)
    (A : Subgroup P) (hA_ab : ∀ a b : A, a * b = b * a) (hA_idx : A.index ≤ J)
    (hA_fin : A.index ≠ 0)
    (N : Subgroup P) (hN_triv : ∀ n ∈ N, ∀ y : D, n • y = y)
    (hfact : ∀ p : P, ∃ n ∈ N, ∃ a ∈ A, p = n * a) :
    Nat.card (MulAction.toPermHom P D).range ≤ J * d := by
  have hA_trans : ∀ x y : D, ∃ a : A, a.1 • x = y := by
    intro x y
    obtain ⟨p, hp⟩ := htrans x y
    obtain ⟨n, hn, a, ha, rfl⟩ := hfact p
    refine ⟨⟨a, ha⟩, ?_⟩
    change a • x = y
    have hna : (n * a) • x = a • x := by rw [mul_smul, hN_triv n hn (a • x)]
    rw [← hna, hp]
  let P_bar : Subgroup (Equiv.Perm D) := (MulAction.toPermHom P D).range
  let φ : P →* P_bar := (MulAction.toPermHom P D).rangeRestrict
  let resA_bar : A →* P_bar := φ.comp A.subtype
  let A_bar : Subgroup P_bar := resA_bar.range
  have hA_bar_ab : ∀ a b : A_bar, a * b = b * a := fun a b => by
    obtain ⟨u, hu⟩ := a
    obtain ⟨v, hv⟩ := b
    obtain ⟨u₀, rfl⟩ := MonoidHom.mem_range.mp hu
    obtain ⟨v₀, rfl⟩ := MonoidHom.mem_range.mp hv
    ext x
    change (resA_bar u₀ * resA_bar v₀).1 x = (resA_bar v₀ * resA_bar u₀).1 x
    rw [← map_mul, ← map_mul]
    change (u₀ * v₀).1 • x = (v₀ * u₀).1 • x
    rw [hA_ab u₀ v₀]
  have hA_bar_card : Nat.card A_bar = d := by
    have hA_bar_trans : ∀ x y : D, ∃ a : A_bar, a.1.1 x = y := fun x y => by
      obtain ⟨a, ha⟩ := hA_trans x y
      exact ⟨⟨resA_bar a, ⟨a, rfl⟩⟩, ha⟩
    let : CommGroup A_bar :=
      { (inferInstance : Group A_bar) with mul_comm := hA_bar_ab }
    classical
    let : MulAction A_bar D :=
      { smul := fun a x => a.1.1 x
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    have hD_ne : Nonempty D := Fintype.card_pos_iff.mp (hD_card.symm ▸ hd)
    obtain ⟨x₀⟩ := hD_ne
    have hstab_bot : MulAction.stabilizer A_bar x₀ = ⊥ := by
      rw [eq_bot_iff]
      intro ⟨a, ha_bar⟩ hfix
      have hfix_all : ∀ y : D, a.1.1 y = y := fun y => by
        obtain ⟨g, rfl⟩ := hA_bar_trans x₀ y
        change (a * g.1).1 x₀ = g.1.1 x₀
        have hcomm : a * g.1 = g.1 * a := congrArg Subtype.val (hA_bar_ab ⟨a, ha_bar⟩ g)
        rw [hcomm]
        change g.1.1 (a.1.1 x₀) = g.1.1 x₀
        have hax0 : a.1.1 x₀ = x₀ := hfix
        rw [hax0]
      ext y
      exact hfix_all y
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A_bar x₀
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hos
    have hstab_card : Nat.card (MulAction.stabilizer A_bar x₀) = 1 := by
      rw [hstab_bot]
      let : Unique (⊥ : Subgroup A_bar) :=
        { default := 1, uniq := fun x => Subtype.ext (Subgroup.mem_bot.mp x.2) }
      exact Nat.card_unique
    rw [hstab_card, mul_one] at hos
    have horb : Nat.card (MulAction.orbit A_bar x₀) = d := by
      have huniv : MulAction.orbit A_bar x₀ = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true]
        exact MulAction.mem_orbit_iff.mpr (hA_bar_trans x₀ y)
      rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hD_card]
    rw [horb] at hos
    exact hos.symm
  have hA_bar_fin : A_bar.index ≠ 0 := by
    have hle_sub : A ≤ (A_bar.comap φ) := fun a ha => ⟨⟨a, ha⟩, rfl⟩
    have : Subgroup.FiniteIndex A := ⟨hA_fin⟩
    have : Finite (P ⧸ A) := inferInstance
    have hsurj : Function.Surjective
        (Quotient.lift (fun x : P => (QuotientGroup.mk x : P ⧸ (A_bar.comap φ))) (fun x y hxy =>
          Quotient.sound (QuotientGroup.leftRel_apply.mpr (hle_sub (QuotientGroup.leftRel_apply.mp hxy))))) := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk x, rfl⟩
    have : Finite (P ⧸ (A_bar.comap φ)) := Finite.of_surjective _ hsurj
    exact Subgroup.index_ne_zero_of_finite
  have hA_bar_idx : A_bar.index ≤ J := by
    have : Subgroup.FiniteIndex A := ⟨hA_fin⟩
    have hle_sub : A ≤ (A_bar.comap φ) := fun a ha => ⟨⟨a, ha⟩, rfl⟩
    have hφ_surj : Function.Surjective φ := MonoidHom.rangeRestrict_surjective _
    have hidx1 : A_bar.index = (A_bar.comap φ).index :=
      (Subgroup.index_comap_of_surjective A_bar hφ_surj).symm
    rw [hidx1]
    exact (Subgroup.index_antitone hle_sub).trans hA_idx
  have : Subgroup.FiniteIndex A_bar := ⟨hA_bar_fin⟩
  have hmul := Subgroup.index_mul_card A_bar
  rw [hA_bar_card] at hmul
  rw [← hmul]
  exact Nat.mul_le_mul_right d hA_bar_idx

end ProfiniteStabilization

/-! ### Part 3: `lem:stabilize` — Normal closure tower `M_n` and stabilization
(`main.tex`, lines 3324–3366) -/

section NormalClosureTower

/-- View an intermediate field `B ≥ K₀` of `E₀ / F` as an `IntermediateField (↥K₀) E₀`. -/
def restrictFromK₀ {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (K₀ B : IntermediateField F E₀) (h : K₀ ≤ B) : IntermediateField (↥K₀) E₀ where
  carrier := {x : E₀ | x ∈ B}
  mul_mem' := fun ha hb => B.mul_mem ha hb
  one_mem' := B.one_mem
  add_mem' := fun ha hb => B.add_mem ha hb
  zero_mem' := B.zero_mem
  inv_mem' := fun _ hx => B.inv_mem hx
  algebraMap_mem' := fun k => h (show k.1 ∈ K₀ from k.2)

/-- View an `IntermediateField (↥K₀) E₀` back as an `IntermediateField F E₀`. -/
def fromK₀ {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (K₀ : IntermediateField F E₀) (L : IntermediateField (↥K₀) E₀) : IntermediateField F E₀ where
  carrier := {x : E₀ | x ∈ L}
  mul_mem' := fun ha hb => L.mul_mem ha hb
  one_mem' := L.one_mem
  add_mem' := fun ha hb => L.add_mem ha hb
  zero_mem' := L.zero_mem
  inv_mem' := fun x hx => L.inv_mem hx
  algebraMap_mem' := fun r => by
    change (algebraMap (↥K₀) E₀) (algebraMap F (↥K₀) r) ∈ L
    exact L.algebraMap_mem (algebraMap F (↥K₀) r)

/-- Normal closure of an intermediate field `B` (`K₀ ≤ B ≤ E₀`) over `K₀` inside a normal
extension `E₀ / F`, viewed as an `IntermediateField F E₀`. -/
def normalClosureOver {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀] [Normal F E₀]
    (K₀ B : IntermediateField F E₀) (h : K₀ ≤ B) : IntermediateField F E₀ :=
  let : Normal (↥K₀) E₀ := Normal.tower_top_of_normal F (↥K₀) E₀
  fromK₀ K₀ (IntermediateField.normalClosure (↥K₀) (↥(restrictFromK₀ K₀ B h)) E₀)

/-- `B ≤ normalClosureOver K₀ B h` always holds. -/
theorem le_normalClosureOver {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀] [Normal F E₀]
    (K₀ B : IntermediateField F E₀) (h : K₀ ≤ B) :
    B ≤ normalClosureOver K₀ B h := by
  let : Normal (↥K₀) E₀ := Normal.tower_top_of_normal F (↥K₀) E₀
  intro x hx
  exact IntermediateField.le_normalClosure (restrictFromK₀ K₀ B h) hx

/-- `K₀`-algebra structure on `normalClosureOver K₀ B h`. -/
instance instAlgebraNormalClosureOver {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀] [Normal F E₀]
    (K₀ B : IntermediateField F E₀) (h : K₀ ≤ B) :
    Algebra (↥K₀) (↥(normalClosureOver K₀ B h)) :=
  let : Normal (↥K₀) E₀ := Normal.tower_top_of_normal F (↥K₀) E₀
  (inferInstance : Algebra (↥K₀) (IntermediateField.normalClosure (↥K₀) (↥(restrictFromK₀ K₀ B h)) E₀))

/-- `IsScalarTower F (↥K₀) (↥(normalClosureOver K₀ B h))`. -/
instance instIsScalarTowerNormalClosureOver {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀] [Normal F E₀]
    (K₀ B : IntermediateField F E₀) (h : K₀ ≤ B) :
    IsScalarTower F (↥K₀) (↥(normalClosureOver K₀ B h)) :=
  let : Normal (↥K₀) E₀ := Normal.tower_top_of_normal F (↥K₀) E₀
  (inferInstance : IsScalarTower F (↥K₀) (IntermediateField.normalClosure (↥K₀) (↥(restrictFromK₀ K₀ B h)) E₀))

/-- `normalClosureOver K₀ B h` is normal over `K₀`. -/
instance normal_normalClosureOver {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀] [Normal F E₀]
    (K₀ B : IntermediateField F E₀) (h : K₀ ≤ B) :
    Normal (↥K₀) (normalClosureOver K₀ B h) := by
  let : Normal (↥K₀) E₀ := Normal.tower_top_of_normal F (↥K₀) E₀
  exact (inferInstance : Normal (↥K₀) (IntermediateField.normalClosure (↥K₀) (↥(restrictFromK₀ K₀ B h)) E₀))

/-- Universal property of `normalClosureOver`: it is the smallest `IntermediateField F E₀`
containing `B` that is normal over `K₀`. -/
theorem normalClosureOver_le_iff {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀] [Normal F E₀]
    (K₀ B E : IntermediateField F E₀) (h : K₀ ≤ B) (hE : K₀ ≤ E)
    (hE_norm : let : Algebra (↥K₀) E := (IntermediateField.inclusion hE).toAlgebra
      Normal (↥K₀) E) :
    normalClosureOver K₀ B h ≤ E ↔ B ≤ E := by
  let : Normal (↥K₀) E₀ := Normal.tower_top_of_normal F (↥K₀) E₀
  let E_K₀ : IntermediateField (↥K₀) E₀ := restrictFromK₀ K₀ E hE
  have : Normal (↥K₀) E_K₀ := hE_norm
  have hiff := IntermediateField.normalClosure_le_iff_of_normal
    (F := ↥K₀) (L := E₀) (K₁ := restrictFromK₀ K₀ B h) (K₂ := E_K₀)
  constructor
  · intro hle
    have hle' : IntermediateField.normalClosure (↥K₀) (↥(restrictFromK₀ K₀ B h)) E₀ ≤ E_K₀ :=
      fun x hx => hle hx
    exact hiff.mp hle'
  · intro hle
    have hle' : IntermediateField.normalClosure (↥K₀) (↥(restrictFromK₀ K₀ B h)) E₀ ≤ E_K₀ :=
      hiff.mpr hle
    exact fun x hx => hle' hx

/-- Diamond-free transport of normality along an `F`-algebra isomorphism of field extensions:
given `[Algebra K₀ E']`, `[Algebra B E]`, `eK : B ≃ₐ[F] K₀`, `eE : E' ≃ₐ[F] E` intertwining
`algebraMap`, and `Normal B E`, we have `Normal K₀ E'`. -/
theorem normal_of_algEquiv_transfer {F K₀ B E' E : Type*}
    [Field F] [Field K₀] [Field B] [Field E'] [Field E]
    [Algebra F K₀] [Algebra F B] [Algebra F E'] [Algebra F E]
    [Algebra K₀ E'] [Algebra B E]
    (eK : B ≃ₐ[F] K₀) (eE : E' ≃ₐ[F] E)
    (hcomm : ∀ k : K₀, eE (algebraMap K₀ E' k) = algebraMap B E (eK.symm k))
    (hnorm : Normal B E) : Normal K₀ E' := by
  have hcomp' : (algebraMap B E).comp eK.symm.toRingHom =
      eE.toRingHom.comp (algebraMap K₀ E') := by
    ext k; exact (hcomm k).symm
  have hcomp : (algebraMap K₀ E').comp eK.toRingHom =
      eE.symm.toRingHom.comp (algebraMap B E) := by
    ext b; exact eE.injective (by simp [hcomm])
  have hint : ∀ x : E', IsIntegral K₀ x := fun x => by
    obtain ⟨p, hp_monic, hp_eval⟩ := (hnorm.out (eE x)).1
    refine ⟨p.map eK.toRingHom, hp_monic.map eK.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    have h2 := congrArg eE.symm.toRingHom hp_eval
    rw [map_zero, Polynomial.hom_eval₂] at h2
    have hx : eE.symm.toRingHom (eE x) = x := eE.symm_apply_apply x
    rw [hx] at h2
    exact h2
  have halg : Algebra.IsAlgebraic K₀ E' := ⟨fun x => (hint x).isAlgebraic⟩
  refine Normal.mk (fun x => ?_)
  have hspl : ((minpoly B (eE x)).map (algebraMap B E)).Splits := Normal.splits hnorm (eE x)
  rw [Polynomial.splits_iff_exists_multiset] at hspl ⊢
  obtain ⟨s, hs⟩ := hspl
  refine ⟨s.map eE.symm, ?_⟩
  have hmin_eq : (minpoly K₀ x).map eK.symm.toRingHom = minpoly B (eE x) := by
    have hp₁_eval : Polynomial.aeval (eE x) ((minpoly K₀ x).map eK.symm.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp']
      change Polynomial.eval₂ (eE.toRingHom.comp (algebraMap K₀ E')) (eE.toRingHom x) (minpoly K₀ x) = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have hq_eval : Polynomial.aeval x ((minpoly B (eE x)).map eK.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      have h2 := Polynomial.hom_eval₂ (minpoly B (eE x)) (algebraMap B E) eE.symm.toRingHom (eE x)
      have h2' : Polynomial.eval₂ (eE.symm.toRingHom.comp (algebraMap B E)) x (minpoly B (eE x)) =
          eE.symm.toRingHom (Polynomial.eval₂ (algebraMap B E) (eE x) (minpoly B (eE x))) := by
        simpa [eE.symm_apply_apply] using h2.symm
      rw [h2', ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have hdvd1 : minpoly B (eE x) ∣ (minpoly K₀ x).map eK.symm.toRingHom :=
      minpoly.dvd B (eE x) hp₁_eval
    have hdvd2 : minpoly K₀ x ∣ (minpoly B (eE x)).map eK.toRingHom :=
      minpoly.dvd K₀ x hq_eval
    have hdeg_le : ((minpoly K₀ x).map eK.symm.toRingHom).natDegree ≤ (minpoly B (eE x)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective eK.symm.injective]
      have hq_ne : ((minpoly B (eE x)).map eK.toRingHom) ≠ 0 :=
        ((minpoly.monic (hnorm.out (eE x)).1).map eK.toRingHom).ne_zero
      exact le_trans (Polynomial.natDegree_le_of_dvd hdvd2 hq_ne)
        (by rw [Polynomial.natDegree_map_eq_of_injective eK.injective])
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hnorm.out (eE x)).1)
      ((minpoly.monic (hint x)).map eK.symm.toRingHom) hdvd1 hdeg_le
  have hmap_eq : (minpoly K₀ x).map (algebraMap K₀ E') =
      ((minpoly B (eE x)).map (algebraMap B E)).map eE.symm.toRingHom := by
    have hring : (algebraMap K₀ E') =
        eE.symm.toRingHom.comp ((algebraMap B E).comp eK.symm.toRingHom) :=
      RingHom.ext fun k => eE.injective (by
        change eE (algebraMap K₀ E' k) = eE (eE.symm (algebraMap B E (eK.symm k)))
        rw [eE.apply_symm_apply]
        exact hcomm k)
    rw [hring, ← Polynomial.map_map, ← Polynomial.map_map, hmin_eq]
  have hlc : ((minpoly B (eE x)).map (algebraMap B E)).leadingCoeff = 1 :=
    ((minpoly.monic (hnorm.out (eE x)).1).map (algebraMap B E)).leadingCoeff
  have hm' : (Multiset.map (Polynomial.map eE.symm.toRingHom ∘ fun a => Polynomial.X - Polynomial.C a) s).prod.leadingCoeff = 1 :=
    (Polynomial.monic_multiset_prod_of_monic s
      (Polynomial.map eE.symm.toRingHom ∘ fun a => Polynomial.X - Polynomial.C a)
      (fun a _ => by simp [Polynomial.monic_X_sub_C])).leadingCoeff
  rw [hmap_eq, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hm', mul_one, hlc, map_one]
  congr 1
  congr 1
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

@[instance_reducible]
private def instAlgebraK₀Comap {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (e : E₀ ≃ₐ[F] E₀) (K₀ E : IntermediateField F E₀)
    (hBE : K₀.map e.toAlgHom ≤ E) : Algebra (↥K₀) (↥(E.comap e.toAlgHom)) where
  algebraMap :=
    { toFun := fun k => ⟨k.1, by change e k.1 ∈ E; exact hBE ⟨k.1, k.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  smul := fun k x => ⟨k.1 * x.1, (E.comap e.toAlgHom).mul_mem (by change e k.1 ∈ E; exact hBE ⟨k.1, k.2, rfl⟩) x.2⟩
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun _ _ => rfl

@[instance_reducible]
def instAlgebraBMapE {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (K₀ E : IntermediateField F E₀) (hBE : K₀ ≤ E) : Algebra (↥K₀) (↥E) where
  algebraMap :=
    { toFun := fun k => ⟨k.1, hBE k.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  smul := fun k x => ⟨k.1 * x.1, E.mul_mem (hBE k.2) x.2⟩
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun _ _ => rfl

/-- Transport normality of `E` over `B = K₀.map e` to `E.comap e` over `K₀` along any
`F`-algebra automorphism `e : E₀ ≃ₐ[F] E₀`. -/
theorem normal_comap_of_algEquiv {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (e : E₀ ≃ₐ[F] E₀) (K₀ E : IntermediateField F E₀)
    (hBE : K₀.map e.toAlgHom ≤ E)
    (hnorm : @Normal (↥(K₀.map e.toAlgHom)) (↥E) _ _ (instAlgebraBMapE (K₀.map e.toAlgHom) E hBE)) :
    @Normal (↥K₀) (↥(E.comap e.toAlgHom)) _ _ (instAlgebraK₀Comap e K₀ E hBE) := by
  let : Algebra (↥(K₀.map e.toAlgHom)) (↥E) := instAlgebraBMapE (K₀.map e.toAlgHom) E hBE
  let : Algebra (↥K₀) (↥(E.comap e.toAlgHom)) := instAlgebraK₀Comap e K₀ E hBE
  let B : IntermediateField F E₀ := K₀.map e.toAlgHom
  let E' : IntermediateField F E₀ := E.comap e.toAlgHom
  let eK : B ≃ₐ[F] K₀ :=
    { toFun := fun b => ⟨e.symm b.1, by obtain ⟨k, hk, hkb⟩ := b.2; simpa [← hkb] using hk⟩
      invFun := fun k => ⟨e k.1, ⟨k, k.2, rfl⟩⟩
      left_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
      right_inv := fun k => Subtype.ext (e.symm_apply_apply k.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e.symm _ _)
      map_add' := fun _ _ => Subtype.ext (map_add e.symm _ _)
      commutes' := fun r => Subtype.ext (e.symm.commutes r) }
  let eE : E' ≃ₐ[F] E :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by change e (e.symm y.1) ∈ E; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      commutes' := fun r => Subtype.ext (e.commutes r) }
  exact normal_of_algEquiv_transfer (K₀ := ↥K₀) (B := ↥B) (E' := ↥E') (E := ↥E) eK eE
    (fun k => Subtype.ext (show e k.1 = e k.1 from rfl)) hnorm

/-- Transport normality from `E.comap e` over `K₀` to `E` over `K₀.map e`. -/
theorem normal_map_of_comap_normal {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (e : E₀ ≃ₐ[F] E₀) (K₀ E : IntermediateField F E₀)
    (hBE : K₀.map e.toAlgHom ≤ E)
    (hnorm : @Normal (↥K₀) (↥(E.comap e.toAlgHom)) _ _ (instAlgebraK₀Comap e K₀ E hBE)) :
    @Normal (↥(K₀.map e.toAlgHom)) (↥E) _ _ (instAlgebraBMapE (K₀.map e.toAlgHom) E hBE) := by
  let : Algebra (↥(K₀.map e.toAlgHom)) (↥E) := instAlgebraBMapE (K₀.map e.toAlgHom) E hBE
  let : Algebra (↥K₀) (↥(E.comap e.toAlgHom)) := instAlgebraK₀Comap e K₀ E hBE
  let B : IntermediateField F E₀ := K₀.map e.toAlgHom
  let E' : IntermediateField F E₀ := E.comap e.toAlgHom
  let eK : B ≃ₐ[F] K₀ :=
    { toFun := fun b => ⟨e.symm b.1, by obtain ⟨k, hk, hkb⟩ := b.2; simpa [← hkb] using hk⟩
      invFun := fun k => ⟨e k.1, ⟨k, k.2, rfl⟩⟩
      left_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
      right_inv := fun k => Subtype.ext (e.symm_apply_apply k.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e.symm _ _)
      map_add' := fun _ _ => Subtype.ext (map_add e.symm _ _)
      commutes' := fun r => Subtype.ext (e.symm.commutes r) }
  let eE : E' ≃ₐ[F] E :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by change e (e.symm y.1) ∈ E; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      commutes' := fun r => Subtype.ext (e.commutes r) }
  exact normal_of_algEquiv_transfer (K₀ := ↥B) (B := ↥K₀) (E' := ↥E) (E := ↥E') eK.symm eE.symm
    (fun b => Subtype.ext (show e.symm b.1 = e.symm b.1 from rfl)) hnorm

/-- Transport `Normal` across an equality of base `IntermediateField`s. -/
private theorem normal_congr {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    {K₁ K₂ E : IntermediateField F E₀} (hK : K₁ = K₂) (h1 : K₁ ≤ E) (h2 : K₂ ≤ E)
    (hn : @Normal (↥K₁) (↥E) _ _ (instAlgebraBMapE K₁ E h1)) :
    @Normal (↥K₂) (↥E) _ _ (instAlgebraBMapE K₂ E h2) := by
  subst hK
  exact hn

/-- Transport `Normal` across an equality of top `IntermediateField`s. -/
private theorem normal_congr_E {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    {K E₁ E₂ : IntermediateField F E₀} (hE : E₁ = E₂) (h1 : K ≤ E₁) (h2 : K ≤ E₂)
    (hn : @Normal (↥K) (↥E₁) _ _ (instAlgebraBMapE K E₁ h1)) :
    @Normal (↥K) (↥E₂) _ _ (instAlgebraBMapE K E₂ h2) := by
  subst hE
  exact hn

/-- Canonical `F`-algebra isomorphism `e ≃ₐ[F] E.map e` sending `x ↦ ⟨e x.1, ⟨x, x.2, rfl⟩⟩`. -/
def equivMapAlg {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (e : E₀ ≃ₐ[F] E₀) (E : IntermediateField F E₀) : E ≃ₐ[F] (E.map e.toAlgHom) where
  toFun x := ⟨e x.1, ⟨x, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨z, hz, hzy⟩ := y.2
    have hyz : e z = y.1 := hzy
    rw [← hyz, e.symm_apply_apply]
    exact hz⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  commutes' r := Subtype.ext (e.commutes r)

/-- Semilinear transfer of finite-dimensionality and degree along `F`-algebra equivalences
`eR : R₁ ≃ₐ[F] R₂` and `eS : S₁ ≃ₐ[F] S₂` satisfying `eS (r • s) = eR r • eS s`. -/
private theorem finDim_finrank_of_semilinear_equiv {F R₁ S₁ R₂ S₂ : Type*}
    [Field F] [Field R₁] [Field S₁] [Field R₂] [Field S₂]
    [Algebra F R₁] [Algebra F S₁] [Algebra F R₂] [Algebra F S₂]
    [Algebra R₁ S₁] [Algebra R₂ S₂]
    (eR : R₁ ≃ₐ[F] R₂) (eS : S₁ ≃ₐ[F] S₂)
    (hsmul : ∀ (r : R₁) (s : S₁), eS (r • s) = eR r • eS s)
    [FiniteDimensional R₁ S₁] :
    FiniteDimensional R₂ S₂ ∧ Module.finrank R₂ S₂ = Module.finrank R₁ S₁ := by
  let b := Module.finBasis R₁ S₁
  let v : Fin (Module.finrank R₁ S₁) → S₂ := fun i => eS (b i)
  have hv_li : LinearIndependent R₂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum := congrArg eS.symm hc
    rw [map_sum, map_zero] at hsum
    have hterm : ∀ j, eS.symm (c j • v j) = eR.symm (c j) • b j := fun j => by
      apply eS.injective
      rw [eS.apply_symm_apply]
      dsimp only [v]
      have h1 := hsmul (eR.symm (c j)) (b j)
      rw [eR.apply_symm_apply] at h1
      exact h1.symm
    simp_rw [hterm] at hsum
    exact eR.symm.injective ((Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun j => eR.symm (c j)) hsum i).trans (map_zero eR.symm).symm)
  have hv_span : ⊤ ≤ Submodule.span R₂ (Set.range v) := by
    intro y _
    have hfy : eS.symm y ∈ Submodule.span R₁ (Set.range b) := b.span_eq ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hfy
    obtain ⟨c, hc⟩ := hfy
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨Finsupp.equivFunOnFinite.symm (fun j => eR (c j)), ?_⟩
    have hsum := congrArg eS hc
    rw [map_finsuppSum, eS.apply_symm_apply,
      Finsupp.sum_fintype _ _ (fun _ => by rw [zero_smul, map_zero])] at hsum
    rw [Finsupp.sum_fintype _ _ (by intro _; simp), ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change eR (c j) • eS (b j) = eS (c j • b j)
    exact (hsmul (c j) (b j)).symm
  let hbasis : Module.Basis (Fin (Module.finrank R₁ S₁)) R₂ S₂ := Module.Basis.mk hv_li hv_span
  exact ⟨Module.Finite.of_basis hbasis, by
    rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]⟩

/-- Normal closure of a finite-dimensional extension `K₁ / K₀` inside a normal ambient field `E₀ / F`
is finite-dimensional over `K₀`. -/
private theorem finiteDimensional_normalClosure_of_finiteDimensional
    {F K₀ K₁ E₀ : Type*} [Field F] [Field K₀] [Field K₁] [Field E₀]
    [Algebra F K₀] [Algebra F E₀] [Algebra K₀ E₀] [Algebra K₀ K₁]
    [IsScalarTower F K₀ E₀] [Normal F E₀]
    [FiniteDimensional K₀ K₁] :
    FiniteDimensional K₀ (IntermediateField.normalClosure K₀ K₁ E₀) := by
  classical
  have hnorm_K : Normal K₀ E₀ := Normal.tower_top_of_normal F K₀ E₀
  have hint_E : ∀ y : E₀, IsIntegral K₀ y := fun y => (hnorm_K.out y).1
  let b := Module.finBasis K₀ K₁
  let rootSet : Fin (Module.finrank K₀ K₁) → Set E₀ := fun i =>
    (((minpoly K₀ (b i)).map (algebraMap K₀ E₀)).roots.toFinset : Set E₀)
  have hroot_fin : ∀ i, (rootSet i).Finite := fun i => Finset.finite_toSet _
  let S : Set E₀ := ⋃ i : Fin (Module.finrank K₀ K₁),
    ⋃ f : K₁ →ₐ[K₀] E₀, ({f (b i)} : Set E₀)
  have hS_fin : S.Finite := by
    have hhom_fin : Finite (K₁ →ₐ[K₀] E₀) := by
      let toProd : (K₁ →ₐ[K₀] E₀) → ∀ i : Fin (Module.finrank K₀ K₁), ↥(rootSet i) := fun f i =>
        ⟨f (b i), by
          change f (b i) ∈ ((minpoly K₀ (b i)).map (algebraMap K₀ E₀)).roots.toFinset
          have hmon : (minpoly K₀ (b i)).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (b i))
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (hmon.map (algebraMap K₀ E₀)).ne_zero,
            Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
          have h1 : Polynomial.aeval (f (b i)) (minpoly K₀ (b i)) = f (Polynomial.aeval (b i) (minpoly K₀ (b i))) := by
            rw [Polynomial.aeval_algHom_apply]
          rw [h1, minpoly.aeval, map_zero]⟩
      have hinj : Function.Injective toProd := fun f₁ f₂ h => by
        ext x
        have hx : x ∈ Submodule.span K₀ (Set.range b) := b.span_eq ▸ Submodule.mem_top
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
        obtain ⟨c, rfl⟩ := hx
        rw [map_finsuppSum, map_finsuppSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [map_smul, map_smul]
        have hi : f₁ (b i) = f₂ (b i) := congrArg Subtype.val (congrFun h i)
        rw [hi]
      exact Finite.of_injective toProd hinj
    refine Set.finite_iUnion fun i => Set.finite_iUnion fun f => Set.finite_singleton _
  have : Finite S := hS_fin
  have hle : IntermediateField.normalClosure K₀ K₁ E₀ ≤ IntermediateField.adjoin K₀ S := by
    rw [IntermediateField.normalClosure]
    refine iSup_le fun f x hx => ?_
    obtain ⟨w, rfl⟩ := hx
    have hw : w ∈ Submodule.span K₀ (Set.range b) := b.span_eq ▸ Submodule.mem_top
    have hsub : Submodule.map f.toLinearMap (Submodule.span K₀ (Set.range b)) =
        Submodule.span K₀ (Set.range (fun i => f (b i))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hmap_span : f w ∈ Submodule.span K₀ (Set.range (fun i => f (b i))) := by
      rw [← hsub]
      exact ⟨w, hw, rfl⟩
    have hle_sub : Submodule.span K₀ (Set.range (fun i => f (b i))) ≤
        (IntermediateField.adjoin K₀ S).toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K₀ S (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨f, rfl⟩⟩)
    exact hle_sub hmap_span
  have hfd_adjoin : FiniteDimensional K₀ ↥(IntermediateField.adjoin K₀ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => hint_E x)
  have hle_sub : (IntermediateField.normalClosure K₀ K₁ E₀).toSubalgebra.toSubmodule ≤
      (IntermediateField.adjoin K₀ S).toSubalgebra.toSubmodule := fun x hx => hle hx
  exact Module.Finite.of_injective
    (Submodule.inclusion hle_sub)
    (Submodule.inclusion_injective hle_sub)

/-- Ambient tower data for §15.3 (`lem:stabilize` and `eq:deck`):
an `F`-automorphism `σ : E₀ ≃ₐ[F] E₀` of a characteristic-`0` normal extension `E₀ / F`,
an intermediate field `K₀ : IntermediateField F E₀` (e.g. `ℂ(S)`, infinite-dimensional over `F = ℂ`),
`σ K₀ ≤ K₀`, and `[K₀ : σ K₀] = δ` (`0 < δ`). -/
structure FixedCoverTower {F : Type*} [Field F] [CharZero F]
    {E₀ : Type*} [Field E₀] [CharZero E₀] [Algebra F E₀] [Normal F E₀]
    (σ : E₀ ≃ₐ[F] E₀) (K₀ : IntermediateField F E₀) where
  hσ_K₀ : K₀.map σ.toAlgHom ≤ K₀
  δ : ℕ
  hδ_pos : 0 < δ
  hdeg1 : @Module.finrank (↥(K₀.map σ.toAlgHom)) (↥K₀) _ _
    (instAlgebraBMapE (K₀.map σ.toAlgHom) K₀ hσ_K₀).toModule = δ

namespace FixedCoverTower

variable {F E₀ : Type*} [Field F] [CharZero F] [Field E₀] [CharZero E₀]
  [Algebra F E₀] [Normal F E₀] {σ : E₀ ≃ₐ[F] E₀} {K₀ : IntermediateField F E₀}

/-- Descending chain `B n = σ^n K₀`. -/
def B (T : FixedCoverTower σ K₀) (n : ℕ) : IntermediateField F E₀ :=
  let _ := T; K₀.map (σ ^ n).toAlgHom

/-- Ascending chain `K_sub n = σ^{-n} K₀ = K₀.comap (σ ^ n)`. -/
def K_sub (T : FixedCoverTower σ K₀) (n : ℕ) : IntermediateField F E₀ :=
  let _ := T; K₀.comap (σ ^ n).toAlgHom

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem map_comap_eq (e : E₀ ≃ₐ[F] E₀) (E : IntermediateField F E₀) :
    (E.comap e.toAlgHom).map e.toAlgHom = E := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy
    exact ⟨e.symm y, by change e (e.symm y) ∈ E; rwa [e.apply_symm_apply], e.apply_symm_apply y⟩

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem comap_map_eq (e : E₀ ≃ₐ[F] E₀) (E : IntermediateField F E₀) :
    (E.map e.toAlgHom).comap e.toAlgHom = E := by
  apply SetLike.ext
  intro x
  change e x ∈ E.map e.toAlgHom ↔ x ∈ E
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := e.injective hyx
    rwa [← this]
  · intro hx
    exact ⟨x, hx, rfl⟩

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem pow_symm_pow_apply (n : ℕ) (x : E₀) : (σ ^ n) ((σ.symm ^ n) x) = x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a := σ), pow_succ' (a := σ.symm), AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      σ.apply_symm_apply, ih]

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem symm_pow_pow_apply (n : ℕ) (x : E₀) : (σ.symm ^ n) ((σ ^ n) x) = x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a := σ.symm), pow_succ' (a := σ), AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      σ.symm_apply_apply, ih]

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem map_pow_le {M : IntermediateField F E₀} (hσM : M.map σ.toAlgHom ≤ M) (n : ℕ) :
    M.map (σ ^ n).toAlgHom ≤ M := by
  induction n with
  | zero =>
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    change (σ ^ 0) x ∈ M
    rw [pow_zero, AlgEquiv.one_apply]
    exact hx
  | succ k ih =>
    rw [pow_succ']
    rintro _ ⟨x, hx, rfl⟩
    exact hσM ⟨(σ ^ k) x, ih ⟨x, hx, rfl⟩, rfl⟩

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem pow_succ'_toAlgHom_apply (n : ℕ) (x : E₀) :
    (σ ^ (n + 1)).toAlgHom x = σ ((σ ^ n) x) := by
  change (σ ^ (n + 1)) x = σ ((σ ^ n) x)
  rw [pow_succ', AlgEquiv.mul_apply]

omit [CharZero F] [CharZero E₀] [Normal F E₀] in
theorem map_pow_succ_le_map {M : IntermediateField F E₀} (hσM : M.map σ.toAlgHom ≤ M) (n : ℕ) :
    M.map (σ ^ (n + 1)).toAlgHom ≤ M.map σ.toAlgHom := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(σ ^ n) x, map_pow_le hσM n ⟨x, hx, rfl⟩, ?_⟩
  change σ ((σ ^ n) x) = (σ ^ (n + 1)) x
  rw [pow_succ', AlgEquiv.mul_apply]

variable (T : FixedCoverTower σ K₀)

theorem B_anti (n : ℕ) : T.B (n + 1) ≤ T.B n := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨σ x, T.hσ_K₀ ⟨x, hx, rfl⟩, by
    change (σ ^ (n + 1)) x = (σ ^ n) (σ x)
    rw [pow_succ, AlgEquiv.mul_apply]⟩

theorem B_le_K₀ (n : ℕ) : T.B n ≤ K₀ := by
  induction n with
  | zero =>
    rintro _ ⟨y, hy, rfl⟩
    change (σ ^ 0) y ∈ K₀
    rw [pow_zero, AlgEquiv.one_apply]
    exact hy
  | succ k ih =>
    rintro _ ⟨x, hx, rfl⟩
    exact ih ⟨σ x, T.hσ_K₀ ⟨x, hx, rfl⟩, by
      change (σ ^ (k + 1)) x = (σ ^ k) (σ x)
      rw [pow_succ, AlgEquiv.mul_apply]⟩

theorem K₀_le_K_sub (n : ℕ) : K₀ ≤ T.K_sub n := by
  induction n with
  | zero =>
    intro x hx
    change (σ ^ 0) x ∈ K₀
    rwa [pow_zero, AlgEquiv.one_apply]
  | succ k ih =>
    intro x hx
    change (σ ^ (k + 1)) x ∈ K₀
    rw [pow_succ', AlgEquiv.mul_apply]
    exact T.hσ_K₀ ⟨(σ ^ k) x, ih hx, rfl⟩

theorem B_succ_map (n : ℕ) : (T.B n).map σ.toAlgHom = T.B (n + 1) := by
  ext y
  simp only [B, IntermediateField.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by
      change (σ ^ (n + 1)) x = σ ((σ ^ n) x)
      rw [pow_succ', AlgEquiv.mul_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(σ ^ n) x, ⟨x, hx, rfl⟩, by
      change σ ((σ ^ n) x) = (σ ^ (n + 1)) x
      rw [pow_succ', AlgEquiv.mul_apply]⟩

theorem B_zero : T.B 0 = K₀ := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    change (σ ^ 0) y = x at hyx
    rw [pow_zero, AlgEquiv.one_apply] at hyx
    rwa [← hyx]
  · intro hx
    exact ⟨x, hx, by change (σ ^ 0) x = x; rw [pow_zero, AlgEquiv.one_apply]⟩

theorem K_sub_zero : T.K_sub 0 = K₀ := by
  ext x
  change (σ ^ 0) x ∈ K₀ ↔ x ∈ K₀
  rw [pow_zero, AlgEquiv.one_apply]

theorem K_sub_succ_mem_iff (n : ℕ) (x : E₀) : x ∈ T.K_sub (n + 1) ↔ (σ ^ n) x ∈ T.K_sub 1 := by
  change (σ ^ (n + 1)) x ∈ K₀ ↔ σ ((σ ^ n) x) ∈ K₀
  rw [pow_succ', AlgEquiv.mul_apply]

instance instAlgebraBE₀ (T : FixedCoverTower σ K₀) (n : ℕ) : Algebra (↥(T.B n)) E₀ where
  algebraMap :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  smul := fun b x => b.1 * x
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun _ _ => rfl

instance instIsScalarTowerFBE₀ (T : FixedCoverTower σ K₀) (n : ℕ) : IsScalarTower F (↥(T.B n)) E₀ :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instNormalBE₀ (T : FixedCoverTower σ K₀) (n : ℕ) : Normal (↥(T.B n)) E₀ :=
  Normal.tower_top_of_normal F (↥(T.B n)) E₀

/-- `M_sub n` is the normal closure of `K₀` over `σ^n K₀` inside `E₀`. -/
def M_sub (T : FixedCoverTower σ K₀) (n : ℕ) : IntermediateField F E₀ :=
  normalClosureOver (T.B n) K₀ (T.B_le_K₀ n)

/-- `L_sub n` is the normal closure of `σ^{-n} K₀` over `K₀` inside `E₀`. -/
def L_sub (T : FixedCoverTower σ K₀) (n : ℕ) : IntermediateField F E₀ :=
  normalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n)

instance instAlgebraK₀L_sub (T : FixedCoverTower σ K₀) (n : ℕ) : Algebra (↥K₀) (T.L_sub n) :=
  instAlgebraNormalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n)

instance instIsScalarTowerFK₀L_sub (T : FixedCoverTower σ K₀) (n : ℕ) :
    IsScalarTower F (↥K₀) (T.L_sub n) :=
  instIsScalarTowerNormalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n)

instance instNormalK₀L_sub (T : FixedCoverTower σ K₀) (n : ℕ) : Normal (↥K₀) (T.L_sub n) :=
  normal_normalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n)

theorem K₀_le_M_sub (n : ℕ) : K₀ ≤ T.M_sub n :=
  le_normalClosureOver (T.B n) K₀ (T.B_le_K₀ n)

theorem B_le_M_sub (n : ℕ) : T.B n ≤ T.M_sub n :=
  (T.B_le_K₀ n).trans (T.K₀_le_M_sub n)

theorem normal_B_M_sub (n : ℕ) :
    @Normal (↥(T.B n)) (↥(T.M_sub n)) _ _ (instAlgebraBMapE (T.B n) (T.M_sub n) (T.B_le_M_sub n)) :=
  normal_normalClosureOver (T.B n) K₀ (T.B_le_K₀ n)

/-- `[K₀ : σ K₀] = δ` derived from `T.hdeg1`. -/
theorem finrank_B1_K₀ (T : FixedCoverTower σ K₀) :
    let : Algebra (↥(T.B 1)) (↥K₀) := instAlgebraBMapE (T.B 1) K₀ (T.B_le_K₀ 1)
    FiniteDimensional (↥(T.B 1)) (↥K₀) ∧
    Module.finrank (↥(T.B 1)) (↥K₀) = T.δ := by
  let : Algebra (↥(T.B 1)) (↥K₀) := instAlgebraBMapE (T.B 1) K₀ (T.B_le_K₀ 1)
  have hB1 : T.B 1 = K₀.map σ.toAlgHom := by
    ext x
    simp only [B, IntermediateField.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [pow_one]⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [pow_one]⟩
  have hcongr : ∀ {K₁ K₂ E : IntermediateField F E₀} (hK : K₁ = K₂) (h1 : K₁ ≤ E) (h2 : K₂ ≤ E)
      (hfin : @FiniteDimensional (↥K₁) (↥E) _ _ (instAlgebraBMapE K₁ E h1).toModule),
      @FiniteDimensional (↥K₂) (↥E) _ _ (instAlgebraBMapE K₂ E h2).toModule ∧
      @Module.finrank (↥K₂) (↥E) _ _ (instAlgebraBMapE K₂ E h2).toModule =
      @Module.finrank (↥K₁) (↥E) _ _ (instAlgebraBMapE K₁ E h1).toModule := by
    rintro K₁ _ E rfl h1 h2 hfin; exact ⟨hfin, rfl⟩
  obtain ⟨hfin, hdeg⟩ := hcongr hB1 T.hσ_K₀ (T.B_le_K₀ 1)
    (Module.finite_of_finrank_pos (T.hdeg1.symm ▸ T.hδ_pos))
  exact ⟨hfin, hdeg.trans T.hdeg1⟩

/-- `[K_sub n : K₀] = δ^n`, so `K_sub n` and `L_sub n` are finite-dimensional over `K₀`. -/
theorem finrank_K_sub_and_finDim_L_sub (n : ℕ) :
    let : Algebra (↥K₀) (↥(T.K_sub n)) := instAlgebraBMapE K₀ (T.K_sub n) (T.K₀_le_K_sub n)
    FiniteDimensional (↥K₀) (↥(T.K_sub n)) ∧
    Module.finrank (↥K₀) (↥(T.K_sub n)) = T.δ ^ n ∧
    FiniteDimensional (↥K₀) (T.L_sub n) := by
  have hK : ∀ k : ℕ,
      let : Algebra (↥K₀) (↥(T.K_sub k)) := instAlgebraBMapE K₀ (T.K_sub k) (T.K₀_le_K_sub k)
      FiniteDimensional (↥K₀) (↥(T.K_sub k)) ∧
      Module.finrank (↥K₀) (↥(T.K_sub k)) = T.δ ^ k := by
    intro k
    induction k with
    | zero =>
      let : Algebra (↥K₀) (↥(T.K_sub 0)) := instAlgebraBMapE K₀ (T.K_sub 0) (T.K₀_le_K_sub 0)
      have heq : T.K_sub 0 = K₀ := T.K_sub_zero
      let e0 : (↥K₀) ≃ₐ[F] (↥(T.K_sub 0)) :=
        { toFun := fun x => ⟨x.1, heq.ge x.2⟩
          invFun := fun x => ⟨x.1, heq.le x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      obtain ⟨hfin0, hdeg0⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥K₀) (S₁ := ↥K₀)
        (R₂ := ↥K₀) (S₂ := ↥(T.K_sub 0)) (AlgEquiv.refl : ↥K₀ ≃ₐ[F] ↥K₀) e0 (fun _ _ => rfl)
      refine ⟨hfin0, ?_⟩
      exact hdeg0.trans (by rw [Module.finrank_self, pow_zero])
    | succ k ih =>
      have hle : T.K_sub k ≤ T.K_sub (k + 1) := fun x hx => by
        rw [T.K_sub_succ_mem_iff]
        change σ ((σ ^ k) x) ∈ K₀
        exact T.hσ_K₀ ⟨(σ ^ k) x, hx, rfl⟩
      have hstep_dim :
          @FiniteDimensional (↥(T.K_sub k)) (↥(T.K_sub (k + 1))) _ _
            (instAlgebraBMapE (T.K_sub k) (T.K_sub (k + 1)) hle).toModule ∧
          @Module.finrank (↥(T.K_sub k)) (↥(T.K_sub (k + 1))) _ _
            (instAlgebraBMapE (T.K_sub k) (T.K_sub (k + 1)) hle).toModule = T.δ := by
        let : Algebra (↥(T.K_sub k)) (↥(T.K_sub (k + 1))) :=
          instAlgebraBMapE (T.K_sub k) (T.K_sub (k + 1)) hle
        let : Algebra (↥K₀) (↥(T.K_sub 1)) :=
          instAlgebraBMapE K₀ (T.K_sub 1) (T.K₀_le_K_sub 1)
        let : Algebra (↥(T.B 1)) (↥K₀) := instAlgebraBMapE (T.B 1) K₀ (T.B_le_K₀ 1)
        have : FiniteDimensional (↥(T.B 1)) (↥K₀) := T.finrank_B1_K₀.1
        let e1 : T.K_sub 1 ≃ₐ[F] K₀ :=
          { toFun := fun z => ⟨σ z.1, z.2⟩
            invFun := fun w => ⟨σ.symm w.1, by change σ (σ.symm w.1) ∈ K₀; rw [σ.apply_symm_apply]; exact w.2⟩
            left_inv := fun z => Subtype.ext (σ.symm_apply_apply z.1)
            right_inv := fun w => Subtype.ext (σ.apply_symm_apply w.1)
            map_mul' := fun _ _ => Subtype.ext (map_mul σ _ _)
            map_add' := fun _ _ => Subtype.ext (map_add σ _ _)
            commutes' := fun r => Subtype.ext (σ.commutes r) }
        let eR1 : (T.B 1) ≃ₐ[F] K₀ := (equivMapAlg σ K₀).symm
        have hsmul1 : ∀ (a : T.B 1) (x : K₀), e1.symm (a • x) = eR1 a • e1.symm x := fun a x => by
          apply Subtype.ext
          change σ.symm (a.1 * x.1) = σ.symm a.1 * σ.symm x.1
          exact map_mul σ.symm a.1 x.1
        obtain ⟨hfin1, hdeg1⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥(T.B 1)) (S₁ := ↥K₀)
          (R₂ := ↥K₀) (S₂ := ↥(T.K_sub 1)) eR1 e1.symm hsmul1
        have : FiniteDimensional (↥K₀) (↥(T.K_sub 1)) := hfin1
        let f : T.K_sub (k + 1) ≃ₐ[F] T.K_sub 1 :=
          { toFun := fun x => ⟨(σ ^ k) x.1, (T.K_sub_succ_mem_iff k x.1).mp x.2⟩
            invFun := fun y => ⟨(σ.symm ^ k) y.1, by
              rw [T.K_sub_succ_mem_iff, pow_symm_pow_apply]
              exact y.2⟩
            left_inv := fun x => Subtype.ext (symm_pow_pow_apply k x.1)
            right_inv := fun y => Subtype.ext (pow_symm_pow_apply k y.1)
            map_mul' := fun _ _ => Subtype.ext (map_mul (σ ^ k) _ _)
            map_add' := fun _ _ => Subtype.ext (map_add (σ ^ k) _ _)
            commutes' := fun r => Subtype.ext ((σ ^ k).commutes r) }
        let g : T.K_sub k ≃ₐ[F] K₀ :=
          { toFun := fun x => ⟨(σ ^ k) x.1, x.2⟩
            invFun := fun w => ⟨(σ.symm ^ k) w.1, by
              change (σ ^ k) ((σ.symm ^ k) w.1) ∈ K₀
              rw [pow_symm_pow_apply]; exact w.2⟩
            left_inv := fun x => Subtype.ext (symm_pow_pow_apply k x.1)
            right_inv := fun w => Subtype.ext (pow_symm_pow_apply k w.1)
            map_mul' := fun _ _ => Subtype.ext (map_mul (σ ^ k) _ _)
            map_add' := fun _ _ => Subtype.ext (map_add (σ ^ k) _ _)
            commutes' := fun r => Subtype.ext ((σ ^ k).commutes r) }
        have hfg' : ∀ (a : K₀) (x : T.K_sub 1), f.symm (a • x) = g.symm a • f.symm x := fun a x => by
          apply Subtype.ext
          change (σ.symm ^ k) (a.1 * x.1) = (σ.symm ^ k) a.1 * (σ.symm ^ k) x.1
          exact map_mul (σ.symm ^ k) a.1 x.1
        obtain ⟨hfin_step, hdeg_step⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥K₀)
          (S₁ := ↥(T.K_sub 1)) (R₂ := ↥(T.K_sub k)) (S₂ := ↥(T.K_sub (k + 1))) g.symm f.symm hfg'
        exact ⟨hfin_step, hdeg_step.trans (hdeg1.trans T.finrank_B1_K₀.2)⟩
      let : Algebra (↥K₀) (↥(T.K_sub (k + 1))) :=
        instAlgebraBMapE K₀ (T.K_sub (k + 1)) (T.K₀_le_K_sub (k + 1))
      let : Algebra (↥K₀) (↥(T.K_sub k)) :=
        instAlgebraBMapE K₀ (T.K_sub k) (T.K₀_le_K_sub k)
      let : Algebra (↥(T.K_sub k)) (↥(T.K_sub (k + 1))) :=
        instAlgebraBMapE (T.K_sub k) (T.K_sub (k + 1)) hle
      have : IsScalarTower (↥K₀) (↥(T.K_sub k)) (↥(T.K_sub (k + 1))) :=
        IsScalarTower.of_algebraMap_eq' rfl
      have : FiniteDimensional (↥(T.K_sub k)) (↥(T.K_sub (k + 1))) := hstep_dim.1
      have : FiniteDimensional (↥K₀) (↥(T.K_sub k)) := ih.1
      have : FiniteDimensional (↥K₀) (↥(T.K_sub (k + 1))) :=
        Module.Finite.trans (↥(T.K_sub k)) (↥(T.K_sub (k + 1)))
      refine ⟨inferInstance, ?_⟩
      rw [← Module.finrank_mul_finrank (↥K₀) (↥(T.K_sub k)) (↥(T.K_sub (k + 1))), ih.2, hstep_dim.2,
        pow_succ]
  let : Algebra (↥K₀) (↥(T.K_sub n)) := instAlgebraBMapE K₀ (T.K_sub n) (T.K₀_le_K_sub n)
  have hfin_K : FiniteDimensional (↥K₀) (↥(T.K_sub n)) := (hK n).1
  have : FiniteDimensional (↥K₀) (↥(restrictFromK₀ K₀ (T.K_sub n) (T.K₀_le_K_sub n))) := hfin_K
  have hfd_L : FiniteDimensional (↥K₀) (T.L_sub n) :=
    finiteDimensional_normalClosure_of_finiteDimensional (F := F) (K₀ := ↥K₀)
      (K₁ := ↥(restrictFromK₀ K₀ (T.K_sub n) (T.K₀_le_K_sub n))) (E₀ := E₀)
  exact ⟨hfin_K, (hK n).2, hfd_L⟩

/-- `[K₀ : σ^n K₀] = δ^n`. -/
theorem finrank_B_K₀ (n : ℕ) :
    let : Algebra (↥(T.B n)) (↥K₀) := instAlgebraBMapE (T.B n) K₀ (T.B_le_K₀ n)
    FiniteDimensional (↥(T.B n)) (↥K₀) ∧
    Module.finrank (↥(T.B n)) (↥K₀) = T.δ ^ n := by
  induction n with
  | zero =>
    let : Algebra (↥(T.B 0)) (↥K₀) := instAlgebraBMapE (T.B 0) K₀ (T.B_le_K₀ 0)
    have heq : T.B 0 = K₀ := T.B_zero
    let e0 : (↥(T.B 0)) ≃ₐ[F] (↥K₀) :=
      { toFun := fun x => ⟨x.1, heq.le x.2⟩
        invFun := fun x => ⟨x.1, heq.ge x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    obtain ⟨hfin0, hdeg0⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥K₀) (S₁ := ↥K₀)
      (R₂ := ↥(T.B 0)) (S₂ := ↥K₀) e0.symm (AlgEquiv.refl : ↥K₀ ≃ₐ[F] ↥K₀) (fun _ _ => rfl)
    refine ⟨hfin0, ?_⟩
    exact hdeg0.trans (by rw [Module.finrank_self, pow_zero])
  | succ k ih =>
    have hle : T.B (k + 1) ≤ T.B k := T.B_anti k
    let : Algebra (↥(T.B (k + 1))) (↥(T.B k)) :=
      instAlgebraBMapE (T.B (k + 1)) (T.B k) hle
    let : Algebra (↥(T.B k)) (↥K₀) :=
      instAlgebraBMapE (T.B k) K₀ (T.B_le_K₀ k)
    let : Algebra (↥(T.B (k + 1))) (↥K₀) :=
      instAlgebraBMapE (T.B (k + 1)) K₀ (T.B_le_K₀ (k + 1))
    let : Algebra (↥(T.B 1)) (↥K₀) :=
      instAlgebraBMapE (T.B 1) K₀ (T.B_le_K₀ 1)
    have : IsScalarTower (↥(T.B (k + 1))) (↥(T.B k)) (↥K₀) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have hstep : FiniteDimensional (↥(T.B (k + 1))) (↥(T.B k)) ∧
        Module.finrank (↥(T.B (k + 1))) (↥(T.B k)) = T.δ := by
      let f : T.B k ≃ₐ[F] K₀ :=
        { toFun := fun b => ⟨(σ.symm ^ k) b.1, by
            obtain ⟨x, hx, hxb⟩ := b.2
            have h1 : (σ.symm ^ k) b.1 = x := by
              rw [← hxb]
              exact symm_pow_pow_apply k x
            rwa [h1]⟩
          invFun := fun x => ⟨(σ ^ k) x.1, ⟨x, x.2, rfl⟩⟩
          left_inv := fun b => Subtype.ext (pow_symm_pow_apply k b.1)
          right_inv := fun x => Subtype.ext (symm_pow_pow_apply k x.1)
          map_mul' := fun _ _ => Subtype.ext (map_mul (σ.symm ^ k) _ _)
          map_add' := fun _ _ => Subtype.ext (map_add (σ.symm ^ k) _ _)
          commutes' := fun r => Subtype.ext ((σ.symm ^ k).commutes r) }
      let g : T.B (k + 1) ≃ₐ[F] T.B 1 :=
        { toFun := fun b => ⟨(σ.symm ^ k) b.1, by
            obtain ⟨x, hx, hxb⟩ := b.2
            refine ⟨x, hx, ?_⟩
            have hb1 : b.1 = (σ ^ (k + 1)) x := hxb.symm
            change σ x = (σ.symm ^ k) b.1
            rw [hb1, pow_succ (a := σ), AlgEquiv.mul_apply, symm_pow_pow_apply k (σ x)]⟩
          invFun := fun b => ⟨(σ ^ k) b.1, by
            obtain ⟨x, hx, hxb⟩ := b.2
            refine ⟨x, hx, ?_⟩
            have hb1 : b.1 = σ x := hxb.symm
            change (σ ^ (k + 1)) x = (σ ^ k) b.1
            rw [hb1, pow_succ, AlgEquiv.mul_apply]⟩
          left_inv := fun b => Subtype.ext (pow_symm_pow_apply k b.1)
          right_inv := fun b => Subtype.ext (symm_pow_pow_apply k b.1)
          map_mul' := fun _ _ => Subtype.ext (map_mul (σ.symm ^ k) _ _)
          map_add' := fun _ _ => Subtype.ext (map_add (σ.symm ^ k) _ _)
          commutes' := fun r => Subtype.ext ((σ.symm ^ k).commutes r) }
      have hfg' : ∀ (a : T.B 1) (x : K₀), f.symm (a • x) = g.symm a • f.symm x := fun a x => by
        apply Subtype.ext
        change (σ ^ k) (a.1 * x.1) = (σ ^ k) a.1 * (σ ^ k) x.1
        exact map_mul (σ ^ k) a.1 x.1
      have : FiniteDimensional (↥(T.B 1)) (↥K₀) := T.finrank_B1_K₀.1
      obtain ⟨hfin_step, hdeg_step⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥(T.B 1))
        (S₁ := ↥K₀) (R₂ := ↥(T.B (k + 1))) (S₂ := ↥(T.B k)) g.symm f.symm hfg'
      exact ⟨hfin_step, hdeg_step.trans T.finrank_B1_K₀.2⟩
    have : FiniteDimensional (↥(T.B k)) (↥K₀) := ih.1
    have : FiniteDimensional (↥(T.B (k + 1))) (↥(T.B k)) := hstep.1
    have : FiniteDimensional (↥(T.B (k + 1))) (↥K₀) :=
      Module.Finite.trans (↥(T.B k)) (↥K₀)
    refine ⟨inferInstance, ?_⟩
    rw [← Module.finrank_mul_finrank (↥(T.B (k + 1))) (↥(T.B k)) (↥K₀), ih.2, hstep.2, pow_succ]
    ring

/-- `M_sub n` is monotone increasing (`M_sub n ≤ M_sub (n + 1)`):
every `B n`-embedding of `K₀` into `E₀` is in particular a `B (n + 1)`-embedding of `K₀` into `E₀`. -/
theorem M_sub_mono (n : ℕ) : T.M_sub n ≤ T.M_sub (n + 1) := by
  let Kn : IntermediateField (↥(T.B n)) E₀ := restrictFromK₀ (T.B n) K₀ (T.B_le_K₀ n)
  let Kn1 : IntermediateField (↥(T.B (n + 1))) E₀ := restrictFromK₀ (T.B (n + 1)) K₀ (T.B_le_K₀ (n + 1))
  intro x hx
  change x ∈ IntermediateField.normalClosure (↥(T.B n)) (↥Kn) E₀ at hx
  change x ∈ IntermediateField.normalClosure (↥(T.B (n + 1))) (↥Kn1) E₀
  let S : Set E₀ := ⋃ f : ↥Kn →ₐ[↥(T.B n)] E₀, (f.fieldRange : Set E₀)
  have hST : ∀ y ∈ S, y ∈ IntermediateField.normalClosure (↥(T.B (n + 1))) (↥Kn1) E₀ := by
    rintro y ⟨_, ⟨f, rfl⟩, z, rfl⟩
    let f1 : ↥Kn1 →ₐ[↥(T.B (n + 1))] E₀ :=
      { toFun := fun w => f ⟨w.1, w.2⟩
        map_one' := f.map_one
        map_mul' := fun _ _ => f.map_mul _ _
        map_zero' := f.map_zero
        map_add' := fun _ _ => f.map_add _ _
        commutes' := fun b => f.commutes ⟨b.1, T.B_anti n b.2⟩ }
    rw [IntermediateField.normalClosure]
    exact le_iSup (fun g : ↥Kn1 →ₐ[↥(T.B (n + 1))] E₀ => g.fieldRange) f1 ⟨⟨z.1, z.2⟩, rfl⟩
  have h1 : x ∈ IntermediateField.adjoin (↥(T.B n)) S := by
    have hle : IntermediateField.normalClosure (↥(T.B n)) (↥Kn) E₀ ≤ IntermediateField.adjoin (↥(T.B n)) S := by
      rw [IntermediateField.normalClosure]
      refine iSup_le fun f => ?_
      exact le_trans
        (fun y hy => IntermediateField.subset_adjoin (↥(T.B n)) (f.fieldRange : Set E₀) hy)
        ((IntermediateField.adjoin_le_iff (F := ↥(T.B n)) (S := (f.fieldRange : Set E₀))
          (T := IntermediateField.adjoin (↥(T.B n)) S)).mpr
          (Set.Subset.trans
            (Set.subset_iUnion (fun g : ↥Kn →ₐ[↥(T.B n)] E₀ => (g.fieldRange : Set E₀)) f)
            (IntermediateField.subset_adjoin (↥(T.B n)) S)))
    exact hle hx
  have hmem : ∀ y ∈ IntermediateField.adjoin (↥(T.B n)) S,
      y ∈ IntermediateField.normalClosure (↥(T.B (n + 1))) (↥Kn1) E₀ := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => exact hST z hz
    | algebraMap b =>
      let f0 : ↥Kn →ₐ[↥(T.B n)] E₀ :=
        { toFun := Subtype.val
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      exact hST b.1 ⟨_, ⟨f0, rfl⟩, ⟨⟨b.1, T.B_le_K₀ n b.2⟩, rfl⟩⟩
    | add _ _ _ _ hpx hpy => exact add_mem hpx hpy
    | inv _ _ hpx => exact inv_mem hpx
    | mul _ _ _ _ hpx hpy => exact mul_mem hpx hpy
  exact hmem x h1

theorem M_sub_mono_le {a b : ℕ} (h : a ≤ b) : T.M_sub a ≤ T.M_sub b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (T.M_sub_mono (a + d))

/-- `σ (M_sub n) ≤ M_sub (n + 1)`. -/
theorem M_sub_map_σ_le (n : ℕ) : (T.M_sub n).map σ.toAlgHom ≤ T.M_sub (n + 1) := by
  have hB_eq : (T.B n).map σ.toAlgHom = T.B (n + 1) := T.B_succ_map n
  have hBn1_le : T.B (n + 1) ≤ T.M_sub (n + 1) := T.B_le_M_sub (n + 1)
  have hBn_map_le : (T.B n).map σ.toAlgHom ≤ T.M_sub (n + 1) := hB_eq.le.trans hBn1_le
  have hnorm_comap : @Normal (↥(T.B n)) (↥((T.M_sub (n + 1)).comap σ.toAlgHom)) _ _
      (instAlgebraK₀Comap σ (T.B n) (T.M_sub (n + 1)) hBn_map_le) := by
    have hnorm := T.normal_B_M_sub (n + 1)
    have hsub : ∀ {K₁ K₂ E : IntermediateField F E₀} (hK : K₁.map σ.toAlgHom = K₂)
        (h1 : K₂ ≤ E),
        @Normal (↥K₂) (↥E) _ _ (instAlgebraBMapE K₂ E h1) →
        @Normal (↥K₁) (↥(E.comap σ.toAlgHom)) _ _
          (instAlgebraK₀Comap σ K₁ E (by rw [hK]; exact h1)) := by
      rintro K₁ _ E rfl h1 hn
      exact normal_comap_of_algEquiv σ K₁ E h1 hn
    exact hsub hB_eq hBn1_le hnorm
  have hK₀_le : K₀ ≤ (T.M_sub (n + 1)).comap σ.toAlgHom := fun x hx =>
    T.K₀_le_M_sub (n + 1) (T.hσ_K₀ ⟨x, hx, rfl⟩)
  have hBn_le : T.B n ≤ (T.M_sub (n + 1)).comap σ.toAlgHom := (T.B_le_K₀ n).trans hK₀_le
  have hMn_le : T.M_sub n ≤ (T.M_sub (n + 1)).comap σ.toAlgHom :=
    (normalClosureOver_le_iff (K₀ := T.B n) (B := K₀) (E := (T.M_sub (n + 1)).comap σ.toAlgHom)
      (T.B_le_K₀ n) hBn_le hnorm_comap).mpr hK₀_le
  rintro _ ⟨x, hx, rfl⟩
  exact hMn_le hx

/-- `L_sub n = (M_sub n).comap (σ ^ n)`. -/
theorem L_sub_eq_comap (n : ℕ) : T.L_sub n = (T.M_sub n).comap (σ ^ n).toAlgHom := by
  have hKsub_map : (T.K_sub n).map (σ ^ n).toAlgHom = K₀ := map_comap_eq (σ ^ n) K₀
  apply le_antisymm
  · have hKsub_le : T.K_sub n ≤ (T.M_sub n).comap (σ ^ n).toAlgHom := fun x hx =>
      T.K₀_le_M_sub n hx
    have hB_le : T.B n ≤ T.M_sub n := T.B_le_M_sub n
    have hnorm : @Normal (↥K₀) (↥((T.M_sub n).comap (σ ^ n).toAlgHom)) _ _
        (instAlgebraK₀Comap (σ ^ n) K₀ (T.M_sub n) hB_le) :=
      normal_comap_of_algEquiv (σ ^ n) K₀ (T.M_sub n) hB_le (T.normal_B_M_sub n)
    have hK₀_comap : K₀ ≤ (T.M_sub n).comap (σ ^ n).toAlgHom :=
      (T.K₀_le_K_sub n).trans hKsub_le
    exact (normalClosureOver_le_iff K₀ (T.K_sub n) ((T.M_sub n).comap (σ ^ n).toAlgHom)
      (T.K₀_le_K_sub n) hK₀_comap hnorm).mpr hKsub_le
  · have hK₀_le : K₀ ≤ (T.L_sub n).map (σ ^ n).toAlgHom := fun y hy => by
      have hy' : y ∈ (T.K_sub n).map (σ ^ n).toAlgHom := by rw [hKsub_map]; exact hy
      rcases hy' with ⟨x, hx, rfl⟩
      exact ⟨x, le_normalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n) hx, rfl⟩
    have hB_le : T.B n ≤ (T.L_sub n).map (σ ^ n).toAlgHom := (T.B_le_K₀ n).trans hK₀_le
    have hnorm : @Normal (↥(T.B n)) (↥((T.L_sub n).map (σ ^ n).toAlgHom)) _ _
        (instAlgebraBMapE (T.B n) ((T.L_sub n).map (σ ^ n).toAlgHom) hB_le) := by
      have hL_B : T.L_sub n = ((T.L_sub n).map (σ ^ n).toAlgHom).comap (σ ^ n).toAlgHom :=
        (comap_map_eq (σ ^ n) (T.L_sub n)).symm
      have hnorm_comap : @Normal (↥K₀) (↥(((T.L_sub n).map (σ ^ n).toAlgHom).comap (σ ^ n).toAlgHom)) _ _
          (instAlgebraK₀Comap (σ ^ n) K₀ ((T.L_sub n).map (σ ^ n).toAlgHom) hB_le) := by
        have hsub : ∀ {E₁ E₂ : IntermediateField F E₀} (hE : E₁ = E₂.comap (σ ^ n).toAlgHom)
            (h1 : K₀ ≤ E₁) (h2 : K₀.map (σ ^ n).toAlgHom ≤ E₂),
            @Normal (↥K₀) (↥E₁) _ _ (instAlgebraBMapE K₀ E₁ h1) →
            @Normal (↥K₀) (↥(E₂.comap (σ ^ n).toAlgHom)) _ _ (instAlgebraK₀Comap (σ ^ n) K₀ E₂ h2) := by
          rintro E₁ E₂ rfl h1 h2 hn; exact hn
        have hK₀_L : K₀ ≤ T.L_sub n :=
          (T.K₀_le_K_sub n).trans (le_normalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n))
        exact hsub hL_B hK₀_L hB_le
          (normal_normalClosureOver K₀ (T.K_sub n) (T.K₀_le_K_sub n))
      exact normal_map_of_comap_normal (σ ^ n) K₀ ((T.L_sub n).map (σ ^ n).toAlgHom) hB_le hnorm_comap
    have hle : T.M_sub n ≤ (T.L_sub n).map (σ ^ n).toAlgHom :=
      (normalClosureOver_le_iff (K₀ := T.B n) (B := K₀) (E := (T.L_sub n).map (σ ^ n).toAlgHom)
        (T.B_le_K₀ n) hB_le hnorm).mpr hK₀_le
    intro x hx
    have hmem : (σ ^ n) x ∈ (T.L_sub n).map (σ ^ n).toAlgHom := hle hx
    rcases hmem with ⟨z, hz, hzx⟩
    have hzx' : z = x := (σ ^ n).injective hzx
    rwa [← hzx']

/-- `[M_sub l : K₀] ≤ J` for all `l ≥ 1` from `|G_l| = [L_sub l : K_0] ≤ J * δ^l`:
since `[L_sub l : K₀] = [M_sub l : B l] = [M_sub l : K₀] * [K₀ : B l] = [M_sub l : K₀] * δ^l`,
cancelling `δ^l > 0` yields `[M_sub l : K₀] ≤ J`. -/
theorem finrank_K₀_M_sub_le {J : ℕ}
    (hG_bd : ∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l)
    {l : ℕ} (hl : 1 ≤ l) :
    let : Algebra (↥K₀) (↥(T.M_sub l)) := instAlgebraBMapE K₀ (T.M_sub l) (T.K₀_le_M_sub l)
    FiniteDimensional (↥K₀) (T.M_sub l) ∧ Module.finrank (↥K₀) (T.M_sub l) ≤ J := by
  let : Algebra (↥K₀) (↥(T.M_sub l)) := instAlgebraBMapE K₀ (T.M_sub l) (T.K₀_le_M_sub l)
  let : Algebra (↥(T.B l)) (↥K₀) := instAlgebraBMapE (T.B l) K₀ (T.B_le_K₀ l)
  let : Algebra (↥(T.B l)) (↥(T.M_sub l)) := instAlgebraBMapE (T.B l) (T.M_sub l) (T.B_le_M_sub l)
  let eLM : T.L_sub l ≃ₐ[F] T.M_sub l :=
    { toFun := fun x => ⟨(σ ^ l) x.1, by
        have hx : x.1 ∈ (T.M_sub l).comap (σ ^ l).toAlgHom := by
          rw [← T.L_sub_eq_comap l]; exact x.2
        exact hx⟩
      invFun := fun y => ⟨(σ.symm ^ l) y.1, by
        rw [T.L_sub_eq_comap]
        change (σ ^ l) ((σ.symm ^ l) y.1) ∈ T.M_sub l
        rw [pow_symm_pow_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (symm_pow_pow_apply l x.1)
      right_inv := fun y => Subtype.ext (pow_symm_pow_apply l y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul (σ ^ l) _ _)
      map_add' := fun _ _ => Subtype.ext (map_add (σ ^ l) _ _)
      commutes' := fun r => Subtype.ext ((σ ^ l).commutes r) }
  let eR : K₀ ≃ₐ[F] T.B l := equivMapAlg (σ ^ l) K₀
  have hsmul : ∀ (a : K₀) (x : T.L_sub l), eLM (a • x) = eR a • eLM x := fun a x => by
    apply Subtype.ext
    change (σ ^ l) (a.1 * x.1) = (σ ^ l) a.1 * (σ ^ l) x.1
    exact map_mul (σ ^ l) a.1 x.1
  have : FiniteDimensional (↥K₀) (T.L_sub l) := (T.finrank_K_sub_and_finDim_L_sub l).2.2
  obtain ⟨hfin_BL_M, hdeg_BL_M⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥K₀) (S₁ := T.L_sub l)
    (R₂ := ↥(T.B l)) (S₂ := T.M_sub l) eR eLM hsmul
  have : FiniteDimensional (↥(T.B l)) (T.M_sub l) := hfin_BL_M
  have : IsScalarTower (↥(T.B l)) (↥K₀) (↥(T.M_sub l)) := IsScalarTower.of_algebraMap_eq' rfl
  have hfin_K₀_M : FiniteDimensional (↥K₀) (T.M_sub l) :=
    Module.Finite.of_restrictScalars_finite (↥(T.B l)) (↥K₀) (T.M_sub l)
  refine ⟨hfin_K₀_M, ?_⟩
  have : Algebra.IsSeparable (↥K₀) (T.L_sub l) := Algebra.IsSeparable.of_integral (↥K₀) (T.L_sub l)
  have : IsGalois (↥K₀) (T.L_sub l) := {}
  have hcard : Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) = Module.finrank (↥K₀) (T.L_sub l) :=
    IsGalois.card_aut_eq_finrank (↥K₀) (T.L_sub l)
  have htower := Module.finrank_mul_finrank (↥(T.B l)) (↥K₀) (T.M_sub l)
  have hB_K₀ : Module.finrank (↥(T.B l)) (↥K₀) = T.δ ^ l := (T.finrank_B_K₀ l).2
  have hmul_eq : T.δ ^ l * Module.finrank (↥K₀) (T.M_sub l) = Module.finrank (↥K₀) (T.L_sub l) := by
    rw [← hB_K₀, htower, ← hdeg_BL_M]
  have hbd := hG_bd l hl
  rw [hcard, ← hmul_eq] at hbd
  exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hbd) (pow_pos T.hδ_pos l)

private theorem eq_of_le_of_finrank_eq {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    {K₀ E₁ E₂ : IntermediateField F E₀}
    (h1 : K₀ ≤ E₁) (h2 : K₀ ≤ E₂) (hle : E₁ ≤ E₂)
    (hfin1 : @FiniteDimensional (↥K₀) (↥E₁) _ _ (instAlgebraBMapE K₀ E₁ h1).toModule)
    (hfin2 : @FiniteDimensional (↥K₀) (↥E₂) _ _ (instAlgebraBMapE K₀ E₂ h2).toModule)
    (hfin : @Module.finrank (↥K₀) (↥E₁) _ _ (instAlgebraBMapE K₀ E₁ h1).toModule =
      @Module.finrank (↥K₀) (↥E₂) _ _ (instAlgebraBMapE K₀ E₂ h2).toModule) :
    E₁ = E₂ := by
  let : Algebra (↥K₀) (↥E₁) := instAlgebraBMapE K₀ E₁ h1
  let : Algebra (↥K₀) (↥E₂) := instAlgebraBMapE K₀ E₂ h2
  let : Algebra (↥E₁) (↥E₂) := instAlgebraBMapE E₁ E₂ hle
  have : IsScalarTower (↥K₀) (↥E₁) (↥E₂) := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (↥K₀) (↥E₁) := hfin1
  have : FiniteDimensional (↥K₀) (↥E₂) := hfin2
  have : FiniteDimensional (↥E₁) (↥E₂) := Module.Finite.right (↥K₀) (↥E₁) (↥E₂)
  have ht := Module.finrank_mul_finrank (↥K₀) (↥E₁) (↥E₂)
  have hpos : 0 < Module.finrank (↥K₀) (↥E₁) := Module.finrank_pos
  have hdeg1 : Module.finrank (↥E₁) (↥E₂) = 1 := by nlinarith
  let f : (↥E₁) →ₐ[↥K₀] (↥E₂) := IsScalarTower.toAlgHom (↥K₀) (↥E₁) (↥E₂)
  have hf_inj : Function.Injective f := (algebraMap (↥E₁) (↥E₂)).injective
  have hrange_top : LinearMap.range f.toLinearMap = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [LinearMap.finrank_range_of_inj hf_inj, finrank_top, hfin]
  apply le_antisymm hle
  intro x hx
  have hmem : (⟨x, hx⟩ : (↥E₂)) ∈ LinearMap.range f.toLinearMap := by
    rw [hrange_top]; trivial
  obtain ⟨y, hy⟩ := hmem
  have hy' : y.1 = x := congrArg Subtype.val hy
  rw [← hy']
  exact y.2

/-- Strict inequality of intermediate fields over `K₀` implies strict inequality of `K₀`-degrees. -/
private theorem finrank_lt_of_lt {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    {K₀ E₁ E₂ : IntermediateField F E₀}
    (h1 : K₀ ≤ E₁) (h2 : K₀ ≤ E₂) (hle : E₁ ≤ E₂) (hne : E₁ ≠ E₂)
    (hfin1 : @FiniteDimensional (↥K₀) (↥E₁) _ _ (instAlgebraBMapE K₀ E₁ h1).toModule)
    (hfin2 : @FiniteDimensional (↥K₀) (↥E₂) _ _ (instAlgebraBMapE K₀ E₂ h2).toModule) :
    @Module.finrank (↥K₀) (↥E₁) _ _ (instAlgebraBMapE K₀ E₁ h1).toModule <
    @Module.finrank (↥K₀) (↥E₂) _ _ (instAlgebraBMapE K₀ E₂ h2).toModule := by
  let : Algebra (↥K₀) (↥E₁) := instAlgebraBMapE K₀ E₁ h1
  let : Algebra (↥K₀) (↥E₂) := instAlgebraBMapE K₀ E₂ h2
  let : Algebra (↥E₁) (↥E₂) := instAlgebraBMapE E₁ E₂ hle
  have : IsScalarTower (↥K₀) (↥E₁) (↥E₂) := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (↥K₀) (↥E₁) := hfin1
  have : FiniteDimensional (↥K₀) (↥E₂) := hfin2
  have : FiniteDimensional (↥E₁) (↥E₂) := Module.Finite.right (↥K₀) (↥E₁) (↥E₂)
  have ht := Module.finrank_mul_finrank (↥K₀) (↥E₁) (↥E₂)
  have hpos : 0 < Module.finrank (↥K₀) (↥E₁) := Module.finrank_pos
  have hgt1 : 1 < Module.finrank (↥E₁) (↥E₂) := by
    by_contra hle1
    have hpos' : 0 < Module.finrank (↥E₁) (↥E₂) := Module.finrank_pos
    have h1' : Module.finrank (↥E₁) (↥E₂) = 1 := by omega
    exact hne (eq_of_le_of_finrank_eq h1 h2 hle hfin1 hfin2 (by rw [← ht, h1', mul_one]))
  nlinarith

/-- Any monotone sequence of intermediate fields `M : ℕ → IntermediateField F E₀` containing `K₀`
that is finite-dimensional over `K₀` with uniformly bounded degree `d n ≤ J` for `n ≥ 1`
stabilizes at some `N₀ ≥ 1`. -/
private theorem exists_stabilize_of_mono_bounded {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (K₀ : IntermediateField F E₀) (M : ℕ → IntermediateField F E₀) (hK₀ : ∀ n, K₀ ≤ M n)
    (hmono : ∀ a b, a ≤ b → M a ≤ M b) {J : ℕ}
    (hfin : ∀ n ≥ 1, @FiniteDimensional (↥K₀) (↥(M n)) _ _ (instAlgebraBMapE K₀ (M n) (hK₀ n)).toModule)
    (hdeg : ∀ n ≥ 1, @Module.finrank (↥K₀) (↥(M n)) _ _ (instAlgebraBMapE K₀ (M n) (hK₀ n)).toModule ≤ J) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, M n = M N₀ := by
  by_contra hno
  push Not at hno
  have hstep : ∀ n : ℕ, ∃ m > n, M n ≠ M m := fun n => by
    obtain ⟨m, hm1, hm2⟩ := hno (max 1 n) (le_max_left 1 n)
    have hlt : max 1 n < m := lt_of_le_of_ne hm1 (fun heq => hm2 (by rw [heq]))
    refine ⟨m, lt_of_le_of_lt (le_max_right 1 n) hlt, fun heq => hm2 ?_⟩
    exact ((le_antisymm ((hmono (max 1 n) m hm1).trans heq.ge)
      (hmono n (max 1 n) (le_max_right 1 n))).trans heq).symm
  let seq : ℕ → ℕ := Nat.rec 1 (fun _ prev => Classical.choose (hstep prev))
  have hseq_ge : ∀ k, 1 ≤ seq k := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (le_of_lt (Classical.choose_spec (hstep (seq k))).1)
  have hseq_lt : ∀ k, seq k < seq (k + 1) := fun k => (Classical.choose_spec (hstep (seq k))).1
  have hseq_ne : ∀ k, M (seq k) ≠ M (seq (k + 1)) := fun k => (Classical.choose_spec (hstep (seq k))).2
  let d : ℕ → ℕ := fun k =>
    @Module.finrank (↥K₀) (↥(M (seq k))) _ _ (instAlgebraBMapE K₀ (M (seq k)) (hK₀ (seq k))).toModule
  have hd_le : ∀ k, d k ≤ J := fun k => hdeg (seq k) (hseq_ge k)
  have hd_lt : ∀ k, d k < d (k + 1) := fun k =>
    finrank_lt_of_lt (hK₀ (seq k)) (hK₀ (seq (k + 1))) (hmono _ _ (le_of_lt (hseq_lt k)))
      (hseq_ne k) (hfin (seq k) (hseq_ge k)) (hfin (seq (k + 1)) (hseq_ge (k + 1)))
  have hlin : ∀ k, d 0 + k ≤ d k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hd_lt k
      omega
  have hbig := hlin (J + 1)
  have hbd := hd_le (J + 1)
  omega

/-- Stabilization of the normal-closure tower `T.M_sub n` at some `N₀ ≥ 1`. -/
theorem exists_stabilize {J : ℕ}
    (hG_bd : ∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      let : Algebra (↥K₀) (T.M_sub N₀) := instAlgebraBMapE K₀ (T.M_sub N₀) (T.K₀_le_M_sub N₀)
      FiniteDimensional (↥K₀) (T.M_sub N₀) ∧
      Module.finrank (↥K₀) (T.M_sub N₀) ≤ J ∧
      (∀ n ≥ N₀, T.M_sub n = T.M_sub N₀) ∧
      (T.M_sub N₀).map σ.toAlgHom ≤ T.M_sub N₀ := by
  obtain ⟨N₀, hN₀1, hstab⟩ := exists_stabilize_of_mono_bounded K₀ T.M_sub T.K₀_le_M_sub
    (fun _ _ h => T.M_sub_mono_le h)
    (fun n hn => (T.finrank_K₀_M_sub_le hG_bd hn).1)
    (fun n hn => (T.finrank_K₀_M_sub_le hG_bd hn).2)
  have hσM : (T.M_sub N₀).map σ.toAlgHom ≤ T.M_sub N₀ := by
    have h1 : (T.M_sub N₀).map σ.toAlgHom ≤ T.M_sub (N₀ + 1) := T.M_sub_map_σ_le N₀
    rwa [hstab (N₀ + 1) (Nat.le_succ N₀)] at h1
  exact ⟨N₀, hN₀1, (T.finrank_K₀_M_sub_le hG_bd hN₀1).1,
    (T.finrank_K₀_M_sub_le hG_bd hN₀1).2, hstab, hσM⟩

private theorem stable_finrank_σM {M : IntermediateField F E₀}
    (hK₀_M : K₀ ≤ M) (hσM : M.map σ.toAlgHom ≤ M)
    (hfinM : @FiniteDimensional (↥K₀) (↥M) _ _ (instAlgebraBMapE K₀ M hK₀_M).toModule) :
    let : Algebra (M.map σ.toAlgHom) M := instAlgebraBMapE (M.map σ.toAlgHom) M hσM
    Module.finrank (M.map σ.toAlgHom) M = T.δ := by
  let : Algebra K₀ M := instAlgebraBMapE K₀ M hK₀_M
  let : Algebra (T.B 1) K₀ := instAlgebraBMapE (T.B 1) K₀ (T.B_le_K₀ 1)
  let : Algebra (T.B 1) M := instAlgebraBMapE (T.B 1) M ((T.B_le_K₀ 1).trans hK₀_M)
  let : Algebra (M.map σ.toAlgHom) M := instAlgebraBMapE (M.map σ.toAlgHom) M hσM
  let : Algebra (T.B 1) (M.map σ.toAlgHom) :=
    instAlgebraBMapE (T.B 1) (M.map σ.toAlgHom) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (IntermediateField.mem_map _).mpr ⟨x, hK₀_M hx, by
        change σ x = (σ ^ 1) x
        rw [pow_one]⟩)
  have : FiniteDimensional (T.B 1) K₀ := T.finrank_B1_K₀.1
  have : FiniteDimensional K₀ M := hfinM
  have : IsScalarTower (T.B 1) K₀ M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (T.B 1) (M.map σ.toAlgHom) M := IsScalarTower.of_algebraMap_eq' rfl
  let eR : K₀ ≃ₐ[F] T.B 1 := equivMapAlg σ K₀
  let eS : M ≃ₐ[F] (M.map σ.toAlgHom) := equivMapAlg σ M
  have hsmul : ∀ (a : K₀) (x : M), eS (a • x) = eR a • eS x := fun a x => by
    apply Subtype.ext
    change σ (a.1 * x.1) = σ a.1 * σ x.1
    exact map_mul σ a.1 x.1
  obtain ⟨hfin_B1_σM, hdeg_B1_σM⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥K₀) (S₁ := M)
    (R₂ := ↥(T.B 1)) (S₂ := M.map σ.toAlgHom) eR eS hsmul
  have : FiniteDimensional (T.B 1) (M.map σ.toAlgHom) := hfin_B1_σM
  have : FiniteDimensional (T.B 1) M := Module.Finite.trans K₀ M
  have : FiniteDimensional (M.map σ.toAlgHom) M :=
    Module.Finite.of_restrictScalars_finite (↥(T.B 1)) (M.map σ.toAlgHom) M
  have ht1 := Module.finrank_mul_finrank (T.B 1) (M.map σ.toAlgHom) M
  have ht2 := Module.finrank_mul_finrank (T.B 1) K₀ M
  have hM_pos : 0 < Module.finrank K₀ M := Module.finrank_pos
  have heq : Module.finrank (M.map σ.toAlgHom) M * Module.finrank K₀ M =
      T.δ * Module.finrank K₀ M := by
    calc Module.finrank (M.map σ.toAlgHom) M * Module.finrank K₀ M
        = Module.finrank (M.map σ.toAlgHom) M * Module.finrank (T.B 1) (M.map σ.toAlgHom) := by
          rw [hdeg_B1_σM]
      _ = Module.finrank (T.B 1) (M.map σ.toAlgHom) * Module.finrank (M.map σ.toAlgHom) M := mul_comm _ _
      _ = Module.finrank (T.B 1) M := ht1
      _ = Module.finrank (T.B 1) K₀ * Module.finrank K₀ M := ht2.symm
      _ = T.δ * Module.finrank K₀ M := by rw [T.finrank_B1_K₀.2]
  exact Nat.eq_of_mul_eq_mul_right hM_pos heq

private theorem stable_finrank_σnM_step {M : IntermediateField F E₀}
    (hσM : M.map σ.toAlgHom ≤ M)
    (hdeg_σM :
      let : Algebra (M.map σ.toAlgHom) M := instAlgebraBMapE (M.map σ.toAlgHom) M hσM
      Module.finrank (M.map σ.toAlgHom) M = T.δ)
    (k : ℕ)
    (hfin_k :
      let : Algebra (M.map (σ ^ k).toAlgHom) M := instAlgebraBMapE _ _ (map_pow_le hσM k)
      FiniteDimensional (M.map (σ ^ k).toAlgHom) M)
    (hdeg_k :
      let : Algebra (M.map (σ ^ k).toAlgHom) M := instAlgebraBMapE _ _ (map_pow_le hσM k)
      Module.finrank (M.map (σ ^ k).toAlgHom) M = T.δ ^ k) :
    let : Algebra (M.map (σ ^ (k + 1)).toAlgHom) M := instAlgebraBMapE _ _ (map_pow_le hσM (k + 1))
    FiniteDimensional (M.map (σ ^ (k + 1)).toAlgHom) M ∧
    Module.finrank (M.map (σ ^ (k + 1)).toAlgHom) M = T.δ ^ (k + 1) := by
  let : Algebra (M.map (σ ^ (k + 1)).toAlgHom) M :=
    instAlgebraBMapE _ _ (map_pow_le hσM (k + 1))
  let : Algebra (M.map σ.toAlgHom) M := instAlgebraBMapE _ _ hσM
  let : Algebra (M.map (σ ^ k).toAlgHom) M := instAlgebraBMapE _ _ (map_pow_le hσM k)
  have hle1 : M.map (σ ^ (k + 1)).toAlgHom ≤ M.map σ.toAlgHom := map_pow_succ_le_map hσM k
  let : Algebra (M.map (σ ^ (k + 1)).toAlgHom) (M.map σ.toAlgHom) :=
    instAlgebraBMapE _ _ hle1
  have : IsScalarTower (M.map (σ ^ (k + 1)).toAlgHom) (M.map σ.toAlgHom) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (M.map σ.toAlgHom) M :=
    Module.finite_of_finrank_pos (hdeg_σM.symm ▸ T.hδ_pos)
  have : FiniteDimensional (M.map (σ ^ k).toAlgHom) M := hfin_k
  let eσM : M ≃ₐ[F] (M.map σ.toAlgHom) := equivMapAlg σ M
  let eR : (M.map (σ ^ (k + 1)).toAlgHom) ≃ₐ[F] (M.map (σ ^ k).toAlgHom) :=
    { toFun := fun y => ⟨σ.symm y.1, by
        rcases y.2 with ⟨z, hz, hzy⟩
        refine ⟨z, hz, ?_⟩
        have hyz : (σ ^ (k + 1)) z = y.1 := hzy
        change (σ ^ k) z = σ.symm y.1
        rw [← hyz, pow_succ', AlgEquiv.mul_apply, σ.symm_apply_apply]⟩
      invFun := fun y => ⟨σ y.1, by
        rcases y.2 with ⟨z, hz, hzy⟩
        refine ⟨z, hz, ?_⟩
        have hyz : (σ ^ k) z = y.1 := hzy
        change (σ ^ (k + 1)) z = σ y.1
        rw [← hyz, pow_succ', AlgEquiv.mul_apply]⟩
      left_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1)
      right_inv := fun y => Subtype.ext (σ.symm_apply_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul σ.symm _ _)
      map_add' := fun _ _ => Subtype.ext (map_add σ.symm _ _)
      commutes' := fun r => Subtype.ext (σ.symm.commutes r) }
  have hsmul' : ∀ (a : M.map (σ ^ k).toAlgHom) (x : M),
      eσM (a • x) = eR.symm a • eσM x := fun a x => by
    apply Subtype.ext
    change σ (a.1 * x.1) = σ a.1 * σ x.1
    exact map_mul σ a.1 x.1
  obtain ⟨hfin_step, hdeg_step⟩ := finDim_finrank_of_semilinear_equiv
    (R₁ := ↥(M.map (σ ^ k).toAlgHom)) (S₁ := M)
    (R₂ := ↥(M.map (σ ^ (k + 1)).toAlgHom)) (S₂ := M.map σ.toAlgHom) eR.symm eσM hsmul'
  have : FiniteDimensional (M.map (σ ^ (k + 1)).toAlgHom) (M.map σ.toAlgHom) := hfin_step
  have : FiniteDimensional (M.map (σ ^ (k + 1)).toAlgHom) M :=
    Module.Finite.trans (M.map σ.toAlgHom) M
  refine ⟨inferInstance, ?_⟩
  rw [← Module.finrank_mul_finrank (M.map (σ ^ (k + 1)).toAlgHom) (M.map σ.toAlgHom) M,
    hdeg_σM, hdeg_step, hdeg_k, pow_succ']
  ring

private theorem stable_finrank_σnM {M : IntermediateField F E₀}
    (hK₀_M : K₀ ≤ M) (hσM : M.map σ.toAlgHom ≤ M)
    (hfinM : @FiniteDimensional (↥K₀) (↥M) _ _ (instAlgebraBMapE K₀ M hK₀_M).toModule)
    (m : ℕ) :
    let : Algebra (M.map (σ ^ m).toAlgHom) M := instAlgebraBMapE _ _ (map_pow_le hσM m)
    FiniteDimensional (M.map (σ ^ m).toAlgHom) M ∧
    Module.finrank (M.map (σ ^ m).toAlgHom) M = T.δ ^ m := by
  have hdeg_σM := T.stable_finrank_σM hK₀_M hσM hfinM
  induction m with
  | zero =>
    let : Algebra (M.map (σ ^ 0).toAlgHom) M :=
      instAlgebraBMapE _ _ (map_pow_le hσM 0)
    have hM0 : M.map (σ ^ 0).toAlgHom = M := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; change (σ ^ 0) y ∈ M; rw [pow_zero, AlgEquiv.one_apply]; exact hy
      · intro hx; exact ⟨x, hx, by change (σ ^ 0) x = x; rw [pow_zero, AlgEquiv.one_apply]⟩
    let e0 : (↥(M.map (σ ^ 0).toAlgHom)) ≃ₐ[F] (↥M) :=
      { toFun := fun x => ⟨x.1, hM0.le x.2⟩
        invFun := fun x => ⟨x.1, hM0.ge x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    obtain ⟨hfin0, hdeg0⟩ := finDim_finrank_of_semilinear_equiv (R₁ := ↥M) (S₁ := ↥M)
      (R₂ := ↥(M.map (σ ^ 0).toAlgHom)) (S₂ := ↥M) e0.symm (AlgEquiv.refl : ↥M ≃ₐ[F] ↥M)
      (fun _ _ => rfl)
    refine ⟨hfin0, ?_⟩
    exact hdeg0.trans (by rw [Module.finrank_self, pow_zero])
  | succ k ih =>
    exact T.stable_finrank_σnM_step hσM hdeg_σM k ih.1 ih.2

private theorem normal_of_map_eq {F E₀ : Type*} [Field F] [Field E₀] [Algebra F E₀]
    (σ : E₀ ≃ₐ[F] E₀) (B E B' E' : IntermediateField F E₀)
    (hB : B.map σ.toAlgHom = B') (hE : E.map σ.toAlgHom = E')
    (hBE : B ≤ E) (hB'E' : B' ≤ E')
    (hNorm : @Normal (↥B) (↥E) _ _ (instAlgebraBMapE B E hBE)) :
    @Normal (↥B') (↥E') _ _ (instAlgebraBMapE B' E' hB'E') := by
  subst hB
  subst hE
  let : Algebra (↥B) (↥E) := instAlgebraBMapE B E hBE
  let : Algebra (↥(B.map σ.toAlgHom)) (↥(E.map σ.toAlgHom)) :=
    instAlgebraBMapE (B.map σ.toAlgHom) (E.map σ.toAlgHom)
      (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hBE hb, rfl⟩)
  let eK : (↥B) ≃ₐ[F] (↥(B.map σ.toAlgHom)) := equivMapAlg σ B
  let eE : (↥E) ≃ₐ[F] (↥(E.map σ.toAlgHom)) := equivMapAlg σ E
  exact normal_of_algEquiv_transfer (K₀ := ↥(B.map σ.toAlgHom)) (B := ↥B)
    (E' := ↥(E.map σ.toAlgHom)) (E := ↥E) eK eE.symm
    (fun b => Subtype.ext rfl)
    hNorm

private theorem stable_normal_Bn1_σM {N₀ n : ℕ} (hn : N₀ ≤ n)
    (hstab : ∀ m ≥ N₀, T.M_sub m = T.M_sub N₀)
    (hBn1_σM : T.B (n + 1) ≤ (T.M_sub N₀).map σ.toAlgHom) :
    let : Algebra (T.B (n + 1)) ((T.M_sub N₀).map σ.toAlgHom) :=
      instAlgebraBMapE (T.B (n + 1)) ((T.M_sub N₀).map σ.toAlgHom) hBn1_σM
    Normal (T.B (n + 1)) ((T.M_sub N₀).map σ.toAlgHom) := by
  have hB_eq : (T.B n).map σ.toAlgHom = T.B (n + 1) := T.B_succ_map n
  have hMn_map_eq : (T.M_sub n).map σ.toAlgHom = (T.M_sub N₀).map σ.toAlgHom :=
    congrArg (fun E => E.map σ.toAlgHom) (hstab n hn)
  have hBn_Mn : T.B n ≤ T.M_sub n := T.B_le_M_sub n
  exact normal_of_map_eq (F := F) (E₀ := E₀) σ (T.B n) (T.M_sub n)
    (T.B (n + 1)) ((T.M_sub N₀).map σ.toAlgHom) hB_eq hMn_map_eq hBn_Mn hBn1_σM
    (T.normal_B_M_sub n)

private theorem stable_normal_σM {N₀ n : ℕ} (hn : N₀ ≤ n)
    (hstab : ∀ m ≥ N₀, T.M_sub m = T.M_sub N₀)
    (hσM : (T.M_sub N₀).map σ.toAlgHom ≤ T.M_sub N₀) :
    let M := T.M_sub N₀
    let : Algebra (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) :=
      instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) (map_pow_succ_le_map hσM n)
    Normal (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) := by
  let M := T.M_sub N₀
  have hBn_M : T.B n ≤ M := by have := T.B_le_M_sub n; rwa [hstab n hn] at this
  have hBn1_σM : T.B (n + 1) ≤ M.map σ.toAlgHom := by
    rw [← T.B_succ_map n]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hBn_M hx, rfl⟩
  let : Algebra (T.B (n + 1)) (M.map σ.toAlgHom) := instAlgebraBMapE (T.B (n + 1)) (M.map σ.toAlgHom) hBn1_σM
  let : Algebra (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) :=
    instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) (map_pow_succ_le_map hσM n)
  let : Algebra (T.B (n + 1)) (M.map (σ ^ (n + 1)).toAlgHom) :=
    instAlgebraBMapE (T.B (n + 1)) (M.map (σ ^ (n + 1)).toAlgHom) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (IntermediateField.mem_map _).mpr ⟨x, T.K₀_le_M_sub N₀ hx, rfl⟩)
  have hnorm_Bn1_σM : Normal (T.B (n + 1)) (M.map σ.toAlgHom) :=
    T.stable_normal_Bn1_σM hn hstab hBn1_σM
  have : IsScalarTower (T.B (n + 1)) (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F (T.B (n + 1)) (M.map (σ ^ (n + 1)).toAlgHom) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact Normal.tower_top_of_normal (F := ↥(T.B (n + 1))) (K := M.map (σ ^ (n + 1)).toAlgHom)
    (E := M.map σ.toAlgHom)

/-- Galois-theoretic properties of the stabilized field `M = T.M_sub N₀` for all `n ≥ N₀`
(`main.tex`, lines 3324–3366). -/
theorem stable_tower_props {N₀ n : ℕ} (hn : N₀ ≤ n)
    (hG_bd : ∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l)
    (hstab : ∀ m ≥ N₀, T.M_sub m = T.M_sub N₀) (hN₀1 : 1 ≤ N₀ := by omega) :
    let M := T.M_sub N₀
    have _ := hN₀1
    have hσM : M.map σ.toAlgHom ≤ M := by
      have h1 := T.M_sub_map_σ_le N₀
      rwa [hstab (N₀ + 1) (Nat.le_succ N₀)] at h1
    have hBn_M : T.B n ≤ M := by have := T.B_le_M_sub n; rwa [hstab n hn] at this
    have hσnM_M : M.map (σ ^ n).toAlgHom ≤ M := map_pow_le hσM n
    have hBn1_σM : T.B (n + 1) ≤ M.map σ.toAlgHom := by
      rw [← T.B_succ_map n]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hBn_M hx, rfl⟩
    have hσn1M_σM : M.map (σ ^ (n + 1)).toAlgHom ≤ M.map σ.toAlgHom :=
      map_pow_succ_le_map hσM n
    let : Algebra (↥(T.B n)) M := instAlgebraBMapE (T.B n) M hBn_M
    let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M := instAlgebraBMapE (M.map (σ ^ n).toAlgHom) M hσnM_M
    let : Algebra (↥(T.B (n + 1))) (M.map σ.toAlgHom) :=
      instAlgebraBMapE (T.B (n + 1)) (M.map σ.toAlgHom) hBn1_σM
    let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) :=
      instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom) hσn1M_σM
    Normal (↥(T.B n)) M ∧
    Normal (↥(M.map (σ ^ n).toAlgHom)) M ∧
    IsGalois (↥(M.map (σ ^ n).toAlgHom)) M ∧
    Nat.card (M ≃ₐ[↥(M.map (σ ^ n).toAlgHom)] M) = T.δ ^ n ∧
    Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) := by
  let M := T.M_sub N₀
  have hσM : M.map σ.toAlgHom ≤ M := by
    have h1 := T.M_sub_map_σ_le N₀
    rwa [hstab (N₀ + 1) (Nat.le_succ N₀)] at h1
  have hBn_M : T.B n ≤ M := by
    have h1 := T.B_le_M_sub n
    rwa [hstab n hn] at h1
  have hσnM_M : M.map (σ ^ n).toAlgHom ≤ M := map_pow_le hσM n
  have hfinM : @FiniteDimensional (↥K₀) (↥M) _ _ (instAlgebraBMapE K₀ M (T.K₀_le_M_sub N₀)).toModule :=
    (T.finrank_K₀_M_sub_le hG_bd hN₀1).1
  have hnorm_Bn : @Normal (↥(T.B n)) (↥M) _ _ (instAlgebraBMapE (T.B n) M hBn_M) :=
    normal_congr_E (hstab n hn) (T.B_le_M_sub n) hBn_M (T.normal_B_M_sub n)
  have hnorm_σnM : @Normal (↥(M.map (σ ^ n).toAlgHom)) (↥M) _ _ (instAlgebraBMapE _ _ hσnM_M) := by
    let : Algebra (↥(T.B n)) M := instAlgebraBMapE (T.B n) M hBn_M
    let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M := instAlgebraBMapE (M.map (σ ^ n).toAlgHom) M hσnM_M
    let : Algebra (↥(T.B n)) (M.map (σ ^ n).toAlgHom) :=
      instAlgebraBMapE (T.B n) (M.map (σ ^ n).toAlgHom) (by
        rintro _ ⟨x, hx, rfl⟩
        exact (IntermediateField.mem_map _).mpr ⟨x, T.K₀_le_M_sub N₀ hx, rfl⟩)
    have : Normal (↥(T.B n)) M := hnorm_Bn
    have : IsScalarTower (↥(T.B n)) (M.map (σ ^ n).toAlgHom) M :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower F (↥(T.B n)) (M.map (σ ^ n).toAlgHom) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower F (M.map (σ ^ n).toAlgHom) M :=
      IsScalarTower.of_algebraMap_eq' rfl
    exact Normal.tower_top_of_normal (F := ↥(T.B n)) (K := M.map (σ ^ n).toAlgHom) (E := M)
  have hgal :
      let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M := instAlgebraBMapE (M.map (σ ^ n).toAlgHom) M hσnM_M
      IsGalois (M.map (σ ^ n).toAlgHom) M := by
    let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M := instAlgebraBMapE (M.map (σ ^ n).toAlgHom) M hσnM_M
    have : Normal (M.map (σ ^ n).toAlgHom) M := hnorm_σnM
    have : Algebra.IsSeparable (M.map (σ ^ n).toAlgHom) M :=
      Algebra.IsSeparable.of_integral (M.map (σ ^ n).toAlgHom) M
    exact {}
  have hdeg_σnM := T.stable_finrank_σnM (T.K₀_le_M_sub N₀) hσM hfinM n
  have hnorm_σM := T.stable_normal_σM hn hstab hσM
  refine ⟨hnorm_Bn, hnorm_σnM, hgal, ?_, hnorm_σM⟩
  let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M := instAlgebraBMapE (M.map (σ ^ n).toAlgHom) M hσnM_M
  have : IsGalois (M.map (σ ^ n).toAlgHom) M := hgal
  have : FiniteDimensional (M.map (σ ^ n).toAlgHom) M := hdeg_σnM.1
  rw [IsGalois.card_aut_eq_finrank (M.map (σ ^ n).toAlgHom) M]
  exact hdeg_σnM.2

/-- **`lem:stabilize` (`main.tex`, lines 3324–3366)**:
under the level-order bound `∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l`,
there exists `N₀ ≥ 1` such that `M := T.M_sub N₀` satisfies `FiniteDimensional (↥K₀) M`,
`Module.finrank (↥K₀) M ≤ J`, `∀ n ≥ N₀, T.M_sub n = M`, `M.map σ ≤ M`, and for all `n ≥ N₀`,
the full Galois-tower properties of `T.stable_tower_props` hold (`Normal (↥(T.B n)) M`,
`Normal (↥(M.map (σ ^ n))) M`, `IsGalois (↥(M.map (σ ^ n))) M` with
`Nat.card (M ≃ₐ[↥(M.map (σ ^ n))] M) = T.δ ^ n`, and `Normal (↥(M.map (σ ^ (n + 1)))) (M.map σ)`). -/
theorem lem_stabilize {J : ℕ}
    (hG_bd : ∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l) :
    ∃ (N₀ : ℕ) (_ : 1 ≤ N₀) (hstab : ∀ n ≥ N₀, T.M_sub n = T.M_sub N₀),
      let M := T.M_sub N₀
      let : Algebra (↥K₀) M := instAlgebraBMapE K₀ M (T.K₀_le_M_sub N₀)
      FiniteDimensional (↥K₀) M ∧
      Module.finrank (↥K₀) M ≤ J ∧
      M.map σ.toAlgHom ≤ M ∧
      (∀ n (hn : N₀ ≤ n),
        let hσM : M.map σ.toAlgHom ≤ M := by
          have h1 := T.M_sub_map_σ_le N₀
          rwa [hstab (N₀ + 1) (Nat.le_succ N₀)] at h1
        let hBn_M : T.B n ≤ M := by have := T.B_le_M_sub n; rwa [hstab n hn] at this
        let : Algebra (↥(T.B n)) M := instAlgebraBMapE (T.B n) M hBn_M
        let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
          instAlgebraBMapE (M.map (σ ^ n).toAlgHom) M (map_pow_le hσM n)
        let : Algebra (↥(T.B (n + 1))) (M.map σ.toAlgHom) :=
          instAlgebraBMapE (T.B (n + 1)) (M.map σ.toAlgHom) (by
            rw [← T.B_succ_map n]; rintro _ ⟨x, hx, rfl⟩
            exact ⟨x, hBn_M hx, rfl⟩)
        let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) :=
          instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom)
            (map_pow_succ_le_map hσM n)
        Normal (↥(T.B n)) M ∧
        Normal (↥(M.map (σ ^ n).toAlgHom)) M ∧
        IsGalois (↥(M.map (σ ^ n).toAlgHom)) M ∧
        Nat.card (M ≃ₐ[↥(M.map (σ ^ n).toAlgHom)] M) = T.δ ^ n ∧
        Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom)) := by
  obtain ⟨N₀, hN₀1, hfin, hdeg, hstab, hσM⟩ := T.exists_stabilize hG_bd
  exact ⟨N₀, hN₀1, hstab, hfin, hdeg, hσM, fun n hn => T.stable_tower_props hn hG_bd hstab hN₀1⟩

end FixedCoverTower

end NormalClosureTower

/-! ### Part 4: Restriction homomorphism `χ_n`, surjectivity, and `eq:deck`
(`main.tex`, lines 3328–3331, 3374–3380) -/

section DeckTransformations

variable {F E₀ : Type*} [Field F] [CharZero F] [Field E₀] [CharZero E₀]
  [Algebra F E₀] [Normal F E₀] {σ : E₀ ≃ₐ[F] E₀}

/-- Conjugated restriction homomorphism `χ_n : Γ (n + 1) →* Γ n`
(`main.tex`, lines 3329–3331, 3376), where `M` is the stable field (`M.map σ ≤ M`,
`Normal (↥(M.map (σ ^ (n + 1)))) (M.map σ)`) and `Γ k := M ≃ₐ[↥(M.map (σ ^ k))] M`.
Defined on `x : M` by `χ_n γ x = σ.symm (γ (σ x))`. -/
def chiHom (M : IntermediateField F E₀) (hσM : M.map σ.toAlgHom ≤ M) (n : ℕ)
    (hNorm : @Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) _ _
      (instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom)
        (FixedCoverTower.map_pow_succ_le_map hσM n))) :
    let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
      instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1))
    let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
      instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
    (M ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] M) →* (M ≃ₐ[↥(M.map (σ ^ n).toAlgHom)] M) := by
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_succ_le_map hσM n)
  let : Algebra (↥(M.map σ.toAlgHom)) M := instAlgebraBMapE _ _ hσM
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1))
  let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
  have : IsScalarTower (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) := ‹_›
  let resHom : (M ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] M) →*
      (M.map σ.toAlgHom ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] M.map σ.toAlgHom) :=
    AlgEquiv.restrictNormalHom (F := ↥(M.map (σ ^ (n + 1)).toAlgHom)) (K₁ := M) (E := M.map σ.toAlgHom)
  let hEquiv : M ≃ₐ[F] (M.map σ.toAlgHom) := equivMapAlg σ M
  let conj : (M.map σ.toAlgHom ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] M.map σ.toAlgHom) →*
      (M ≃ₐ[↥(M.map (σ ^ n).toAlgHom)] M) :=
    { toFun := fun ψ =>
        { toFun := fun x => hEquiv.symm (ψ (hEquiv x))
          invFun := fun x => hEquiv.symm (ψ.symm (hEquiv x))
          left_inv := fun x => by simp [hEquiv]
          right_inv := fun x => by simp [hEquiv]
          map_mul' := fun x y => by simp [map_mul]
          map_add' := fun x y => by simp [map_add]
          commutes' := fun y => by
            apply Subtype.ext
            have hy_mem : y.1 ∈ M := by
              rcases y.2 with ⟨w, hw, hwy⟩
              rw [← hwy]
              exact FixedCoverTower.map_pow_le hσM n ⟨w, hw, rfl⟩
            have hy_n1 : σ y.1 ∈ M.map (σ ^ (n + 1)).toAlgHom := by
              rcases y.2 with ⟨w, hw, hwy⟩
              refine (IntermediateField.mem_map _).mpr ⟨w, hw, ?_⟩
              rw [← hwy, FixedCoverTower.pow_succ'_toAlgHom_apply]
              rfl
            have hfix : ψ (algebraMap (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) ⟨σ y.1, hy_n1⟩) =
                algebraMap (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) ⟨σ y.1, hy_n1⟩ :=
              ψ.commutes ⟨σ y.1, hy_n1⟩
            have hval : σ.symm (ψ (hEquiv ⟨y.1, hy_mem⟩)).1 = y.1 := by
              have h1 := congrArg (fun z : M.map σ.toAlgHom => σ.symm z.1) hfix
              have hL : σ.symm (ψ (algebraMap (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) ⟨σ y.1, hy_n1⟩)).1 =
                  σ.symm (ψ (hEquiv ⟨y.1, hy_mem⟩)).1 :=
                congrArg (fun z : M.map σ.toAlgHom => σ.symm z.1) (congrArg ψ (Subtype.ext rfl))
              have hR : σ.symm (algebraMap (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) ⟨σ y.1, hy_n1⟩).1 =
                  σ.symm (σ y.1) := rfl
              have h2 : σ.symm (ψ (hEquiv ⟨y.1, hy_mem⟩)).1 = σ.symm (σ y.1) := by
                rw [hL, hR] at h1
                exact h1
              rw [h2, σ.symm_apply_apply]
            exact hval }
      map_one' := by ext x; simp
      map_mul' := fun ψ₁ ψ₂ => by ext x; simp }
  exact conj.comp resHom

omit [CharZero F] [Normal F E₀] in
/-- `chiHom` evaluates as `σ.symm (γ (σ x))` on every `x : M`. -/
theorem chiHom_apply (M : IntermediateField F E₀) (hσM : M.map σ.toAlgHom ≤ M) (n : ℕ)
    (hNorm : @Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) _ _
      (instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom)
        (FixedCoverTower.map_pow_succ_le_map hσM n)))
    (γ : @AlgEquiv (↥(M.map (σ ^ (n + 1)).toAlgHom)) M M _ _ _
      (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1)))
      (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1)))) (x : M) :
    let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
      instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
    ((chiHom (σ := σ) M hσM n hNorm γ) x).1 = σ.symm (γ ⟨σ x.1, hσM ⟨x, x.2, rfl⟩⟩).1 := by
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_succ_le_map hσM n)
  let : Algebra (↥(M.map σ.toAlgHom)) M := instAlgebraBMapE _ _ hσM
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1))
  let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
  have : IsScalarTower (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) := hNorm
  dsimp only [chiHom]
  have hc := AlgEquiv.restrictNormal_commutes (F := ↥(M.map (σ ^ (n + 1)).toAlgHom))
    γ (M.map σ.toAlgHom) (equivMapAlg σ M x)
  exact congrArg (fun z : M => σ.symm z.1) hc

/-- **Surjectivity of `χ_n : Γ (n + 1) →* Γ n` (`main.tex`, lines 3374–3380)**:
when `M` is normal over `T.B (n + 1) = σ^{n+1} K₀`, `K₀ ≤ M`, `M.map σ ≤ M`,
and `M.map σ` is normal over `M.map (σ ^ (n + 1))`, every `τ ∈ Γ n` lifts to `γ ∈ Γ (n + 1)`
with `χ_n γ = τ`. -/
theorem chi_surjective {K₀ : IntermediateField F E₀}
    (T : FixedCoverTower σ K₀) (M : IntermediateField F E₀)
    (hσM : M.map σ.toAlgHom ≤ M) (hK₀_M : K₀ ≤ M) (n : ℕ)
    (hNorm_B : @Normal (↥(T.B (n + 1))) M _ _
      (instAlgebraBMapE (T.B (n + 1)) M (by
        rintro _ ⟨x, hx, rfl⟩
        exact FixedCoverTower.map_pow_le hσM (n + 1) ⟨x, hK₀_M hx, rfl⟩)))
    (hNorm_σ : @Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) _ _
      (instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom)
        (FixedCoverTower.map_pow_succ_le_map hσM n))) :
    Function.Surjective (chiHom (σ := σ) M hσM n hNorm_σ) := by
  let : Algebra (↥(T.B (n + 1))) M :=
    instAlgebraBMapE (T.B (n + 1)) M (by
      rintro _ ⟨x, hx, rfl⟩
      exact FixedCoverTower.map_pow_le hσM (n + 1) ⟨x, hK₀_M hx, rfl⟩)
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1))
  let : Algebra (↥(M.map σ.toAlgHom)) M := instAlgebraBMapE _ _ hσM
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_succ_le_map hσM n)
  let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
  have : IsScalarTower (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hB_n1_σn1M : T.B (n + 1) ≤ M.map (σ ^ (n + 1)).toAlgHom := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hK₀_M hx, rfl⟩
  let : Algebra (↥(T.B (n + 1))) (M.map (σ ^ (n + 1)).toAlgHom) :=
    instAlgebraBMapE (T.B (n + 1)) (M.map (σ ^ (n + 1)).toAlgHom) hB_n1_σn1M
  have : IsScalarTower (↥(T.B (n + 1))) (M.map (σ ^ (n + 1)).toAlgHom) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F (↥(T.B (n + 1))) (M.map (σ ^ (n + 1)).toAlgHom) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Normal (↥(T.B (n + 1))) M := hNorm_B
  have : Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    Normal.tower_top_of_normal (F := ↥(T.B (n + 1))) (K := M.map (σ ^ (n + 1)).toAlgHom) (E := M)
  intro τ
  have hM_pow : ∀ k, M.map (σ ^ k).toAlgHom ≤ M := FixedCoverTower.map_pow_le hσM
  let hEquiv : M ≃ₐ[F] (M.map σ.toAlgHom) := equivMapAlg σ M
  let ψ : (M.map σ.toAlgHom) ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] (M.map σ.toAlgHom) :=
    { toFun := fun z => hEquiv (τ (hEquiv.symm z))
      invFun := fun z => hEquiv (τ.symm (hEquiv.symm z))
      left_inv := fun z => by simp [hEquiv]
      right_inv := fun z => by simp [hEquiv]
      map_mul' := fun _ _ => by simp [map_mul]
      map_add' := fun _ _ => by simp [map_add]
      commutes' := fun b => by
        apply Subtype.ext
        have hb_mem : σ.symm b.1 ∈ M.map (σ ^ n).toAlgHom := by
          obtain ⟨x, hx, hxb⟩ := b.2
          have h1 : σ.symm b.1 = (σ ^ n) x := by
            rw [← hxb]
            change σ.symm ((σ ^ (n + 1)).toAlgHom x) = (σ ^ n) x
            rw [FixedCoverTower.pow_succ'_toAlgHom_apply, σ.symm_apply_apply]
          rw [h1]
          exact ⟨x, hx, rfl⟩
        have hfix : τ (algebraMap (↥(M.map (σ ^ n).toAlgHom)) M ⟨σ.symm b.1, hb_mem⟩) =
            algebraMap (↥(M.map (σ ^ n).toAlgHom)) M ⟨σ.symm b.1, hb_mem⟩ :=
          τ.commutes ⟨σ.symm b.1, hb_mem⟩
        have hb_eq : hEquiv.symm (algebraMap (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) b) =
            algebraMap (↥(M.map (σ ^ n).toAlgHom)) M ⟨σ.symm b.1, hb_mem⟩ :=
          Subtype.ext rfl
        change (hEquiv (τ (hEquiv.symm (algebraMap (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) b)))).1 = b.1
        rw [hb_eq, hfix]
        exact σ.apply_symm_apply b.1 }
  let γ : M ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] M :=
    ψ.liftNormal (F := ↥(M.map (σ ^ (n + 1)).toAlgHom)) (E := M)
  refine ⟨γ, ?_⟩
  ext x
  rw [chiHom_apply]
  have hx_eq : γ ⟨σ x.1, hσM ⟨x, x.2, rfl⟩⟩ =
      algebraMap (↥(M.map σ.toAlgHom)) M (ψ (hEquiv x)) :=
    AlgEquiv.liftNormal_commutes (F := ↥(M.map (σ ^ (n + 1)).toAlgHom))
      (K₁ := ↥(M.map σ.toAlgHom)) (K₂ := ↥(M.map σ.toAlgHom)) ψ M (hEquiv x)
  rw [hx_eq]
  change σ.symm (hEquiv (τ (hEquiv.symm (hEquiv x)))).1 = (τ x).1
  simp [hEquiv, equivMapAlg]

/-- Geometric point map `h : Y ⇢ Y` induced by `σ|_M : M ↪ M`, acting on `M`-points `p : M →ₐ[F] E₀`
by `(hPt p) y = p (σ y)`. -/
def hPt (M : IntermediateField F E₀) (hσM : M.map σ.toAlgHom ≤ M) (p : M →ₐ[F] E₀) : M →ₐ[F] E₀ :=
  p.comp ({ toFun := fun x => ⟨σ x.1, hσM ⟨x, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one σ)
            map_mul' := fun _ _ => Subtype.ext (map_mul σ _ _)
            map_zero' := Subtype.ext (map_zero σ)
            map_add' := fun _ _ => Subtype.ext (map_add σ _ _)
            commutes' := fun r => Subtype.ext (σ.commutes r) } : M →ₐ[F] M)

/-- `k`-fold iterate `(hPtN k p) y = p ((σ ^ k) y)`. -/
def hPtN (M : IntermediateField F E₀) (hσM : M.map σ.toAlgHom ≤ M) (k : ℕ)
    (p : M →ₐ[F] E₀) : M →ₐ[F] E₀ :=
  p.comp ({ toFun := fun x => ⟨(σ ^ k) x.1, FixedCoverTower.map_pow_le hσM k ⟨x, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one (σ ^ k))
            map_mul' := fun _ _ => Subtype.ext (map_mul (σ ^ k) _ _)
            map_zero' := Subtype.ext (map_zero (σ ^ k))
            map_add' := fun _ _ => Subtype.ext (map_add (σ ^ k) _ _)
            commutes' := fun r => Subtype.ext ((σ ^ k).commutes r) } : M →ₐ[F] M)

omit [CharZero F] [Normal F E₀] in
/-- **`eq:deck` (`main.tex`, lines 3374–3380)**:
for every `n : ℕ`, `γ ∈ Γ (n + 1)` (`M ≃ₐ[↥(M.map (σ ^ (n + 1)).toAlgHom)] M`), `x : M`,
and `M`-point `p : M →ₐ[F] E₀`:
1. On function fields `M`: `γ (h^* x) = h^* (χ_n γ x)` (`(γ ⟨σ x.1, _⟩).1 = σ ((χ_n γ x).1)`);
2. On point maps (`eq:deck` 1): `h ∘ γ = χ_n(γ) ∘ h` (`hPt M hσM (p.comp γF) = (hPt M hσM p).comp χF`);
3. On point maps (`eq:deck` 2): `h^{n+1} ∘ γ = h^{n+1}` (`hPtN M hσM (n + 1) (p.comp γF) = hPtN M hσM (n + 1) p`). -/
theorem eq_deck (M : IntermediateField F E₀) (hσM : M.map σ.toAlgHom ≤ M) (n : ℕ)
    (hNorm : @Normal (↥(M.map (σ ^ (n + 1)).toAlgHom)) (M.map σ.toAlgHom) _ _
      (instAlgebraBMapE (M.map (σ ^ (n + 1)).toAlgHom) (M.map σ.toAlgHom)
        (FixedCoverTower.map_pow_succ_le_map hσM n)))
    (γ : @AlgEquiv (↥(M.map (σ ^ (n + 1)).toAlgHom)) M M _ _ _
      (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1)))
      (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1)))) (x : M) :
    let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
      instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1))
    let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
      instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
    let : IsScalarTower F (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower F (↥(M.map (σ ^ n).toAlgHom)) M :=
      IsScalarTower.of_algebraMap_eq' rfl
    let γF : M ≃ₐ[F] M :=
      { γ with
        commutes' := fun r => by
          rw [IsScalarTower.algebraMap_apply F (↥(M.map (σ ^ (n + 1)).toAlgHom)) M r]
          exact γ.commutes (algebraMap F (↥(M.map (σ ^ (n + 1)).toAlgHom)) r) }
    let χF : M ≃ₐ[F] M :=
      { (chiHom (σ := σ) M hσM n hNorm γ) with
        commutes' := fun r => by
          rw [IsScalarTower.algebraMap_apply F (↥(M.map (σ ^ n).toAlgHom)) M r]
          exact (chiHom (σ := σ) M hσM n hNorm γ).commutes (algebraMap F (↥(M.map (σ ^ n).toAlgHom)) r) }
    (γ ⟨σ x.1, hσM ⟨x, x.2, rfl⟩⟩).1 = σ ((chiHom (σ := σ) M hσM n hNorm γ x)).1 ∧
    (∀ p : M →ₐ[F] E₀,
      hPt (σ := σ) M hσM (p.comp γF.toAlgHom) =
        (hPt (σ := σ) M hσM p).comp χF.toAlgHom) ∧
    (∀ p : M →ₐ[F] E₀,
      hPtN (σ := σ) M hσM (n + 1) (p.comp γF.toAlgHom) =
        hPtN (σ := σ) M hσM (n + 1) p) := by
  let : Algebra (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1))
  let : Algebra (↥(M.map (σ ^ n).toAlgHom)) M :=
    instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n)
  let : IsScalarTower F (↥(M.map (σ ^ (n + 1)).toAlgHom)) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F (↥(M.map (σ ^ n).toAlgHom)) M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let γF : M ≃ₐ[F] M :=
    { γ with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply F (↥(M.map (σ ^ (n + 1)).toAlgHom)) M r]
        exact γ.commutes (algebraMap F (↥(M.map (σ ^ (n + 1)).toAlgHom)) r) }
  let χF : M ≃ₐ[F] M :=
    { (chiHom (σ := σ) M hσM n hNorm γ) with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply F (↥(M.map (σ ^ n).toAlgHom)) M r]
        exact (chiHom (σ := σ) M hσM n hNorm γ).commutes (algebraMap F (↥(M.map (σ ^ n).toAlgHom)) r) }
  have h1 : ∀ z : M, (γ ⟨σ z.1, hσM ⟨z, z.2, rfl⟩⟩).1 = σ ((chiHom (σ := σ) M hσM n hNorm γ z)).1 := fun z => by
    rw [chiHom_apply, σ.apply_symm_apply]
  refine ⟨h1 x, fun p => ?_, fun p => ?_⟩
  · ext y
    change p (γ ⟨σ y.1, hσM ⟨y, y.2, rfl⟩⟩) =
      p ⟨σ ((chiHom (σ := σ) M hσM n hNorm γ) y).1, hσM ⟨_, (chiHom (σ := σ) M hσM n hNorm γ y).2, rfl⟩⟩
    exact congrArg (fun z : M => p z) (Subtype.ext (h1 y))
  · ext y
    change p (γ ⟨(σ ^ (n + 1)) y.1, FixedCoverTower.map_pow_le hσM (n + 1) ⟨y, y.2, rfl⟩⟩) =
      p ⟨(σ ^ (n + 1)) y.1, FixedCoverTower.map_pow_le hσM (n + 1) ⟨y, y.2, rfl⟩⟩
    have hmem : (σ ^ (n + 1)) y.1 ∈ M.map (σ ^ (n + 1)).toAlgHom := ⟨y, y.2, rfl⟩
    exact congrArg (fun z : M => p z) (γ.commutes ⟨(σ ^ (n + 1)) y.1, hmem⟩)

end DeckTransformations

end DML.FixedCoverGalois
