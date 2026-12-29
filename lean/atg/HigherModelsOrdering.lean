import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.KrullDimension
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Ordering preimages of a rational map and Galois closures (§15.1)

Formalizes §15.1 (`main.tex` lines 3087–3129):
- Part 1: Finite étale `δ`-ary inverse tree over the dense open `O_l`, ordered configuration
  components dominating each coordinate, and full ordering (`δ^l` distinct points) giving a
  component birational to the Galois closure `W_l` (`full_ordering_birational_W_l`,
  `full_perm_kernel_trivial`).
- Part 2: Splitting curve genus–degree inequality `eq:splitgeneral`
  (`2g(T) - 2 ≤ 2 m (m!)`, `m ≤ δ^l`) from Riemann–Hurwitz on curves of genus `≤ 1`.
- Part 3: Proper closed projection lemma for dominant morphisms of integral schemes with
  `dim Z ≤ dim S` (`image_proper_closed_ne_univ`), exterior tensor product polarization
  degree bound, bounded `D_i` for any general-type configuration component
  (`config_bounded_degrees_of_gt`), natural density-1 intersection lemma, and the rapid-case
  proof (`eq:rapid`) that `W_l` is not of general type (`rapid_W_l_contradicts_gt`).
-/

noncomputable section

namespace DML.HigherModelsOrdering

open AlgebraicGeometry CategoryTheory Filter Set Topology

/-! ### Part 1: Finite étale `δ`-ary inverse tree and full ordering birational to `W_l` -/

/-- A finite étale `δ`-ary inverse tree of depth `l` over a target `S` (`main.tex`, lines 3095–3099).
At each depth `k ≤ l`, `Fiber k` maps to the common target `S`, with `parent` maps
`Fiber (k + 1) → Fiber k` commuting with `target`. Over the dense open `etaleOpen ⊆ S`,
the depth-`k` fiber has cardinality `δ^k` and every vertex at depth `k < l` has `δ` children. -/
structure FiniteEtaleInvTree (S : Type) (δ l : ℕ) where
  Fiber : ℕ → Type
  target : ∀ k, Fiber k → S
  parent : ∀ {k}, k < l → Fiber (k + 1) → Fiber k
  target_parent : ∀ {k} (hk : k < l) (y : Fiber (k + 1)),
    target (k + 1) y = target k (parent hk y)
  etaleOpen : Set S
  depthCard : ∀ x ∈ etaleOpen, ∀ k ≤ l,
    Nat.card {y : Fiber k // target k y = x} = δ ^ k
  childCard : ∀ x ∈ etaleOpen, ∀ {k} (hk : k < l)
    (u : {v : Fiber k // target k v = x}),
    Nat.card {y : Fiber (k + 1) // target (k + 1) y = x ∧ parent hk y = u.1} = δ

/-- Depth-`l` fiber cardinality over any point of the étale open `O_l` is `δ^l`. -/
theorem FiniteEtaleInvTree.card_depth_l {S : Type} {δ l : ℕ}
    (T : FiniteEtaleInvTree S δ l) {x : S} (hx : x ∈ T.etaleOpen) :
    Nat.card {y : T.Fiber l // T.target l y = x} = δ ^ l :=
  T.depthCard x hx l le_rfl

/-- For any `r ≤ |α|` on a finite type `α`, there exists an injective `r`-tuple of elements of `α`
(ordering any `r ≤ δ^l` distinct depth-`l` preimages over `O_l`). -/
theorem card_ordered_tuples {α : Type*} [Fintype α] {r : ℕ} (hr : r ≤ Fintype.card α) :
    ∃ f : Fin r → α, Function.Injective f := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨fun i => e ⟨i.1, lt_of_lt_of_le i.2 hr⟩, fun i j hij => ?_⟩
  have h1 : (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin (Fintype.card α)) =
      ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := e.injective hij
  exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card α) → ℕ) h1)

/-- **Full permutation kernel triviality (`main.tex`, lines 3103–3105)**:
if a group `G` acts faithfully on a set `I` of `δ^l` ordered depth-`l` points, then any subgroup
fixing all `i : I` is trivial (the kernel of the full permutation action). -/
theorem full_perm_kernel_trivial {G I : Type*} [Group G] [MulAction G I]
    (hfaith : ∀ g : G, (∀ i : I, g • i = i) → g = 1)
    (H : Subgroup G) (hfix : ∀ g ∈ H, ∀ i : I, g • i = i) :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  exact Subgroup.mem_bot.mpr (hfaith g (hfix g hg))

/-- The full permutation representation `G →* Equiv.Perm I` of a faithful action is injective. -/
theorem permRep_injective_of_faithful {G I : Type*} [Group G] [MulAction G I]
    (hfaith : ∀ g : G, (∀ i : I, g • i = i) → g = 1) :
    Function.Injective (MulAction.toPermHom G I) := by
  intro g₁ g₂ h
  have hker : g₁⁻¹ * g₂ = 1 := by
    apply hfaith
    intro i
    have h1 : (MulAction.toPermHom G I g₁⁻¹) ((MulAction.toPermHom G I g₁) i) =
        (MulAction.toPermHom G I g₁⁻¹) ((MulAction.toPermHom G I g₂) i) :=
      congrArg (fun e : Equiv.Perm I => (MulAction.toPermHom G I g₁⁻¹) (e i)) h
    have h2 : i = g₁⁻¹ • (g₂ • i) := by
      simpa [MulAction.toPermHom_apply, mul_smul] using h1
    rw [mul_smul]
    exact h2.symm
  exact inv_mul_eq_one.mp hker

/-- An injective `K₀`-algebra homomorphism between finite extensions of the same `finrank` is
bijective, yielding an `AlgEquiv`. -/
private def algEquivOfFinrankEq {K₀ A B : Type*} [Field K₀] [Field A] [Algebra K₀ A]
    [FiniteDimensional K₀ A] [Field B] [Algebra K₀ B] [FiniteDimensional K₀ B]
    (φ : A →ₐ[K₀] B) (hfin : Module.finrank K₀ A = Module.finrank K₀ B) : A ≃ₐ[K₀] B :=
  AlgEquiv.ofBijective φ
    ⟨φ.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := φ.toLinearMap) hfin).mp φ.injective⟩

/-- **Full ordering component birational to `W_l` (`main.tex`, lines 3103–3105)**:
let `L / K₀` be a finite Galois extension of degree `δ^l` over a field of characteristic `0`,
generated over `K₀` by the images of `δ^l` distinct `K₀`-embeddings `ι : Fin (δ^l) → (K_l →ₐ[K₀] L)`.
Then:
1. any `σ : L ≃ₐ[K₀] L` fixing all `δ^l` ordered embeddings is the identity (the kernel of the
   full permutation action is trivial);
2. `Gal(L / K₀)` permutes the `δ^l` ordered embeddings simply transitively;
3. `|Gal(L / K₀)| = δ^l`. -/
theorem full_ordering_birational_W_l {K₀ K_l L : Type*} [Field K₀] [CharZero K₀]
    [Field K_l] [Algebra K₀ K_l] [FiniteDimensional K₀ K_l]
    [Field L] [Algebra K₀ L] [FiniteDimensional K₀ L] [IsGalois K₀ L]
    {δ l : ℕ} (hdeg : Module.finrank K₀ L = δ ^ l)
    (ι : Fin (δ ^ l) → (K_l →ₐ[K₀] L))
    (hι_inj : Function.Injective ι)
    (hgen : IntermediateField.adjoin K₀
      (⋃ j : Fin (δ ^ l), Set.range (fun x : K_l => ι j x)) = ⊤) :
    (∀ σ : L ≃ₐ[K₀] L, (∀ j : Fin (δ ^ l), ∀ x : K_l, σ (ι j x) = ι j x) → σ = 1) ∧
    (∀ i j : Fin (δ ^ l), ∃! σ : L ≃ₐ[K₀] L, ∀ x : K_l, σ (ι i x) = ι j x) ∧
    Fintype.card (L ≃ₐ[K₀] L) = δ ^ l := by
  have hfix : ∀ σ : L ≃ₐ[K₀] L, (∀ j : Fin (δ ^ l), ∀ x : K_l, σ (ι j x) = ι j x) → σ = 1 := by
    intro σ hσ
    ext x
    let S : IntermediateField K₀ L :=
      { carrier := {y : L | σ y = y}
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
        zero_mem' := by simp
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
        algebraMap_mem' := fun r => by simp [AlgEquiv.commutes] }
    have htop : IntermediateField.adjoin K₀
        (⋃ j : Fin (δ ^ l), Set.range (fun y : K_l => ι j y)) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y hy
      simp only [Set.mem_iUnion, Set.mem_range] at hy
      obtain ⟨j, z, rfl⟩ := hy
      exact hσ j z
    rw [hgen] at htop
    exact htop IntermediateField.mem_top
  have hcard_aut : Fintype.card (L ≃ₐ[K₀] L) = δ ^ l := by
    rw [← Nat.card_eq_fintype_card]
    exact (IsGalois.card_aut_eq_finrank K₀ L).trans hdeg
  have hfin_Kl : Module.finrank K₀ K_l = δ ^ l := by
    have hδ_pos : 0 < δ ^ l := by
      have hL_pos : 0 < Module.finrank K₀ L := Module.finrank_pos
      omega
    let j₀ : Fin (δ ^ l) := ⟨0, hδ_pos⟩
    have hle_L : Module.finrank K₀ K_l ≤ Module.finrank K₀ L :=
      LinearMap.finrank_le_finrank_of_injective (f := (ι j₀).toLinearMap) (ι j₀).injective
    let eL : L →ₐ[K₀] AlgebraicClosure L :=
      IsAlgClosed.lift (R := K₀) (S := L) (M := AlgebraicClosure L)
    have hinj_emb : Function.Injective (fun φ : K_l →ₐ[K₀] L => eL.comp φ) := by
      intro φ₁ φ₂ h
      ext x
      exact eL.injective (AlgHom.congr_fun h x)
    have hle : Fintype.card (K_l →ₐ[K₀] L) ≤ Fintype.card (K_l →ₐ[K₀] AlgebraicClosure L) :=
      Fintype.card_le_of_injective _ hinj_emb
    have hge : Fintype.card (Fin (δ ^ l)) ≤ Fintype.card (K_l →ₐ[K₀] L) :=
      Fintype.card_le_of_injective ι hι_inj
    have hcard_eq : Fintype.card (K_l →ₐ[K₀] AlgebraicClosure L) = Module.finrank K₀ K_l :=
      AlgHom.card (F := K₀) (E := K_l) (K := AlgebraicClosure L)
    rw [hcard_eq] at hle
    rw [Fintype.card_fin] at hge
    omega
  let iso : Fin (δ ^ l) → (K_l ≃ₐ[K₀] L) :=
    fun j => algEquivOfFinrankEq (ι j) (hfin_Kl.trans hdeg.symm)
  have hiso_apply : ∀ j x, iso j x = ι j x := fun _ _ => rfl
  have htrans : ∀ i j : Fin (δ ^ l), ∃! σ : L ≃ₐ[K₀] L, ∀ x : K_l, σ (ι i x) = ι j x := by
    intro i j
    refine ⟨(iso i).symm.trans (iso j), fun x => ?_, fun σ hσ => ?_⟩
    · change iso j ((iso i).symm (iso i x)) = iso j x
      rw [AlgEquiv.symm_apply_apply]
    · ext x
      obtain ⟨z, rfl⟩ := (iso i).surjective x
      change σ (iso i z) = iso j ((iso i).symm (iso i z))
      rw [AlgEquiv.symm_apply_apply, hiso_apply i z, hiso_apply j z]
      exact hσ z
  exact ⟨hfix, htrans, hcard_aut⟩

/-! ### Part 2: Splitting curve genus–degree inequality `eq:splitgeneral` -/

/-- **Riemann–Hurwitz bound for the Galois closure of a curve cover (`eq:splitgeneral`,
`main.tex`, lines 3107–3114 & 1238–1246)**:
if `E → C` is a finite morphism of smooth projective curves of degree `m ≥ 1` with `g(C) ≤ 1`
and `g(E) ≤ 1`, then the total ramification `R = ∑ (e_P - 1)` satisfies `R ≤ 2 m`; if `T → C`
is its Galois closure of degree `d ≤ m!`, with at most `R` branch values each contributing at
most `d` to the ramification of `T → C`, then
`2 * (g(T) : ℤ) - 2 ≤ 2 * (m : ℤ) * (m.factorial : ℤ)`. -/
theorem riemann_hurwitz_splitting_galois_bound {gC gE gT : ℤ} {m d : ℕ}
    (hm : 0 < m) (hgC0 : 0 ≤ gC) (hgC : gC ≤ 1) (hgE : gE ≤ 1)
    (_hRH_E : (2 * gE - 2) - m * (2 * gC - 2) ≥ 0)
    (hd_le : d ≤ m.factorial)
    (hRH_T : 2 * gT - 2 ≤ (d : ℤ) * ((2 * gC - 2) + ((2 * gE - 2) - m * (2 * gC - 2)))) :
    2 * gT - 2 ≤ 2 * (m : ℤ) * (m.factorial : ℤ) := by
  have h2gC_le : 2 * gC - 2 ≤ 0 := by linarith
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hm_mul_ge : -2 * (m : ℤ) ≤ (m : ℤ) * (2 * gC - 2) := by nlinarith
  have hR_le : (2 * gE - 2) - m * (2 * gC - 2) ≤ 2 * (m : ℤ) := by linarith
  have hm_pos_z : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hd_z : (d : ℤ) ≤ (m.factorial : ℤ) := Int.ofNat_le.mpr hd_le
  have hmul_le : (2 * gC - 2) + ((2 * gE - 2) - m * (2 * gC - 2)) ≤ 2 * (m : ℤ) := by linarith
  have hd_mul : (d : ℤ) * ((2 * gC - 2) + ((2 * gE - 2) - m * (2 * gC - 2))) ≤
      (m.factorial : ℤ) * (2 * (m : ℤ)) := by
    have h1 : (d : ℤ) * ((2 * gC - 2) + ((2 * gE - 2) - m * (2 * gC - 2))) ≤
        (d : ℤ) * (2 * (m : ℤ)) :=
      mul_le_mul_of_nonneg_left hmul_le (Int.natCast_nonneg d)
    have h2 : (d : ℤ) * (2 * (m : ℤ)) ≤ (m.factorial : ℤ) * (2 * (m : ℤ)) :=
      mul_le_mul_of_nonneg_right hd_z (by linarith)
    exact h1.trans h2
  linarith

/-- **Combined `eq:splitgeneral` (`main.tex`, line 3113)**:
`2 g(T) - 2 ≤ 2 m_{i,i+l} (m_{i,i+l})!` and `m_{i,i+l} ≤ δ^l`. -/
theorem eq_splitgeneral {gT : ℤ} {m δ l : ℕ}
    (hm_le : m ≤ δ ^ l) (hgT : 2 * gT - 2 ≤ 2 * (m : ℤ) * (m.factorial : ℤ)) :
    2 * gT - 2 ≤ 2 * (m : ℤ) * (m.factorial : ℤ) ∧ (m : ℝ) ≤ (δ : ℝ) ^ l := by
  refine ⟨hgT, ?_⟩
  exact_mod_cast hm_le

/-! ### Part 3: Proper closed projections, configuration degree bounds, and rapid-case `W_l` -/

private theorem krullDim_le_of_strictMono_aux {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) (hf : StrictMono f) : Order.krullDim α ≤ Order.krullDim β := by
  unfold Order.krullDim
  refine iSup_le fun p => ?_
  have hq : (p.map f hf).length = p.length := p.map_length f hf
  rw [← hq]
  exact le_iSup (fun q : LTSeries β => (q.length : WithBot ℕ∞)) (p.map f hf)

private theorem isClosed_image_of_isClosed_subset {Z : Type*} [TopologicalSpace Z]
    {C K : Set Z} (hC : IsClosed C) (hKC : K ⊆ C) (hK : IsClosed (Subtype.val ⁻¹' K : Set C)) :
    IsClosed K := by
  rw [← isOpen_compl_iff]
  have hK_compl : IsOpen ((Subtype.val ⁻¹' K : Set C)ᶜ) := hK.isOpen_compl
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hK_compl
  have hcompl : Kᶜ = Cᶜ ∪ U := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hz
      by_cases hzC : z ∈ C
      · right
        have hmem : (⟨z, hzC⟩ : C) ∈ (Subtype.val ⁻¹' K : Set C)ᶜ := hz
        rw [← hU_eq] at hmem
        exact hmem
      · exact Or.inl hzC
    · rintro (hzC | hzU) hzK
      · exact hzC (hKC hzK)
      · have hmem : (⟨z, hKC hzK⟩ : C) ∈ Subtype.val ⁻¹' U := hzU
        rw [hU_eq] at hmem
        exact hmem hzK
  rw [hcompl]
  exact hC.isOpen_compl.union hU_open

/-- In any irreducible topological space `Z`, a proper irreducible closed subset `C ⊊ Z` has
strictly smaller topological Krull dimension whenever `topologicalKrullDim Z ≠ ⊤`. -/
theorem topologicalKrullDim_lt_of_proper_closed {Z : Type*} [TopologicalSpace Z]
    [IrreducibleSpace Z] (hdim_ne_top : topologicalKrullDim Z ≠ ⊤)
    {C : Set Z} (hC_irred : IsIrreducible C) (hC_closed : IsClosed C) (hC_ne : C ≠ Set.univ) :
    topologicalKrullDim C < topologicalKrullDim Z := by
  let cC : TopologicalSpace.IrreducibleCloseds Z := ⟨C, hC_irred, hC_closed⟩
  let cU : TopologicalSpace.IrreducibleCloseds Z :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
  have hlt : cC < cU := lt_of_le_of_ne (Set.subset_univ C) fun h =>
    hC_ne (congrArg TopologicalSpace.IrreducibleCloseds.carrier h)
  let f : TopologicalSpace.IrreducibleCloseds C →o TopologicalSpace.IrreducibleCloseds Z :=
    { toFun := fun K =>
        ⟨Subtype.val '' K.1,
          K.2.image (Subtype.val : C → Z) (continuous_subtype_val.continuousOn),
          isClosed_image_of_isClosed_subset hC_closed
            (by rintro _ ⟨x, _, rfl⟩; exact x.2)
            (by
              have hpre : (Subtype.val : C → Z) ⁻¹' (Subtype.val '' K.1) = K.1 := by
                ext x; simp
              rw [hpre]; exact K.3)⟩
      monotone' := fun _ _ h => Set.image_mono h }
  have hf_strict : StrictMono f := fun K₁ K₂ h => by
    refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
    ext x
    constructor
    · intro hx
      have : x.1 ∈ (f K₁).1 := ⟨x, hx, rfl⟩
      rw [congrArg TopologicalSpace.IrreducibleCloseds.carrier heq] at this
      obtain ⟨y, hy, hyx⟩ := this
      cases Subtype.ext hyx
      exact hy
    · intro hx
      have : x.1 ∈ (f K₂).1 := ⟨x, hx, rfl⟩
      rw [← congrArg TopologicalSpace.IrreducibleCloseds.carrier heq] at this
      obtain ⟨y, hy, hyx⟩ := this
      cases Subtype.ext hyx
      exact hy
  have : IrreducibleSpace C :=
    { isPreirreducible_univ := fun U V hU hV hUc hVc => by
        obtain ⟨tU, htU_open, htU_eq⟩ := isOpen_induced_iff.mp hU
        obtain ⟨tV, htV_open, htV_eq⟩ := isOpen_induced_iff.mp hV
        obtain ⟨u, _, huU⟩ := hUc
        obtain ⟨v, _, hvV⟩ := hVc
        have hu_tU : u.1 ∈ C ∩ tU := ⟨u.2, by rw [← Set.mem_preimage, htU_eq]; exact huU⟩
        have hv_tV : v.1 ∈ C ∩ tV := ⟨v.2, by rw [← Set.mem_preimage, htV_eq]; exact hvV⟩
        obtain ⟨x, hxC, hxUV⟩ := hC_irred.2 tU tV htU_open htV_open ⟨u.1, hu_tU⟩ ⟨v.1, hv_tV⟩
        refine ⟨⟨x, hxC⟩, trivial, ?_, ?_⟩
        · rw [← htU_eq]; exact hxUV.1
        · rw [← htV_eq]; exact hxUV.2
      toNonempty := by
        obtain ⟨z₀, hz₀⟩ := hC_irred.1
        exact ⟨⟨z₀, hz₀⟩⟩ }
  let cCtop : TopologicalSpace.IrreducibleCloseds C :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ C, isClosed_univ⟩
  have hf_top : f cCtop = cC := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hle_height : topologicalKrullDim C ≤ (Order.height cC : WithBot ℕ∞) := by
    unfold topologicalKrullDim Order.krullDim
    refine iSup_le fun p => ?_
    have hq : (p.map f hf_strict).length ≤ Order.height cC :=
      Order.length_le_height (show (p.map f hf_strict).last ≤ cC by
        rw [← hf_top]; exact f.monotone (Set.subset_univ p.last.1))
    have hlen : (p.length : ℕ∞) ≤ Order.height cC := by
      have h1 : ((p.length : ℕ) : ℕ∞) = ((p.map f hf_strict).length : ℕ∞) :=
        congrArg Nat.cast (p.map_length f hf_strict).symm
      rw [h1]
      exact_mod_cast hq
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast hlen : (p.length : ℕ∞) ≤ Order.height cC)
  have hC_le_Z : topologicalKrullDim C ≤ topologicalKrullDim Z :=
    topologicalKrullDim_subspace_le Z C
  refine lt_of_le_of_ne hC_le_Z fun heq => ?_
  have hZ_le : topologicalKrullDim Z ≤ (Order.height cC : WithBot ℕ∞) := heq ▸ hle_height
  have hne_top : Order.height cC ≠ ⊤ := by
    intro htop
    have hall_len : ∀ m : ℕ, ((m + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
      intro m
      have hsup : (⨆ (p : LTSeries (TopologicalSpace.IrreducibleCloseds Z))
          (_ : p.last = cC), (p.length : ℕ∞)) = ⊤ := by
        rw [← Order.height_eq_iSup_last_eq cC, htop]
      have hex_m : ∃ p : LTSeries (TopologicalSpace.IrreducibleCloseds Z),
          p.last = cC ∧ m < p.length := by
        by_contra hall
        push Not at hall
        have hle_m : (⨆ (p : LTSeries (TopologicalSpace.IrreducibleCloseds Z))
            (_ : p.last = cC), (p.length : ℕ∞)) ≤ (m : ℕ∞) :=
          iSup₂_le fun p hp => by exact_mod_cast hall p hp
        rw [hsup] at hle_m
        exact not_le_of_gt (ENat.natCast_lt_top m) hle_m
      obtain ⟨p, hp_last, hp_gt⟩ := hex_m
      let q' : LTSeries (TopologicalSpace.IrreducibleCloseds Z) :=
        p.snoc cU (by rw [hp_last]; exact hlt)
      have hq'_gt : m + 1 ≤ q'.length := by
        change m + 1 ≤ p.length + 1
        omega
      have hq'_le : (q'.length : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
        unfold topologicalKrullDim Order.krullDim
        exact le_iSup (fun r : LTSeries (TopologicalSpace.IrreducibleCloseds Z) => (r.length : WithBot ℕ∞)) q'
      have hcast : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (q'.length : WithBot ℕ∞) := by exact_mod_cast hq'_gt
      exact hcast.trans hq'_le
    have hZ_top : topologicalKrullDim Z = ⊤ := by
      by_contra hne
      cases hZ : topologicalKrullDim Z with
      | bot =>
        have h1 := hall_len 0
        rw [hZ] at h1
        exact absurd h1 (not_le_of_gt (WithBot.bot_lt_coe 1))
      | coe a =>
        rcases eq_or_ne a ⊤ with rfl | ha_ne
        · exact hne (by rw [hZ]; rfl)
        · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha_ne
          have h1 := hall_len n
          rw [hZ] at h1
          have hcast : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast h1
          have hnat : n + 1 ≤ n := by
            have hrew : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by rfl
            rw [hrew] at hcast
            exact ENat.natCast_le_natCast.mp (by simpa [ENat.natCast_add] using hcast)
          omega
    exact hdim_ne_top hZ_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  obtain ⟨q, hq_len, hq_last⟩ :
      ∃ q : LTSeries (TopologicalSpace.IrreducibleCloseds Z), q.length = n ∧ q.last = cC := by
    have hsup : (⨆ (p : LTSeries (TopologicalSpace.IrreducibleCloseds Z))
        (_ : p.last = cC), (p.length : ℕ∞)) = (n : ℕ∞) := by
      rw [← Order.height_eq_iSup_last_eq cC, hn]
    have hfin : ∀ m : ℕ, m < n → ∃ p : LTSeries (TopologicalSpace.IrreducibleCloseds Z),
        p.last = cC ∧ m < p.length := by
      intro m hm
      by_contra hall
      push Not at hall
      have hle_m : (⨆ (p : LTSeries (TopologicalSpace.IrreducibleCloseds Z))
          (_ : p.last = cC), (p.length : ℕ∞)) ≤ (m : ℕ∞) := by
        refine iSup₂_le fun p hp => ?_
        exact_mod_cast hall p hp
      rw [hsup] at hle_m
      have hnat : n ≤ m := by exact_mod_cast hle_m
      omega
    by_cases hn0 : n = 0
    · exact ⟨RelSeries.singleton _ cC, by simp [hn0], rfl⟩
    · obtain ⟨p, hp_last, hp_gt⟩ := hfin (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)
      have hp_le : p.length ≤ n := by
        have h1 : p.length ≤ Order.height cC := Order.length_le_height (le_of_eq hp_last)
        have h2 : (p.length : ℕ∞) ≤ (n : ℕ∞) := h1.trans (le_of_eq hn.symm)
        exact_mod_cast h2
      have hp_eq : p.length = n := by omega
      exact ⟨p, hp_eq, hp_last⟩
  have hq_lt : q.last < cU := by rw [hq_last]; exact hlt
  let q' : LTSeries (TopologicalSpace.IrreducibleCloseds Z) := q.snoc cU hq_lt
  have hq'_len : q'.length = n + 1 := by
    change q.length + 1 = n + 1
    rw [hq_len]
  have hq'_le : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
    unfold topologicalKrullDim Order.krullDim
    have hmem := le_iSup
      (fun p : LTSeries (TopologicalSpace.IrreducibleCloseds Z) => (p.length : WithBot ℕ∞)) q'
    simpa only [hq'_len] using hmem
  have hZ_le' : topologicalKrullDim Z ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    rw [hn]; exact hZ_le
  have hq'_le2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
    hq'_le.trans hZ_le'
  have hcast : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
    exact_mod_cast hq'_le2
  have hnat : n + 1 ≤ n := by
    have : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by rfl
    rw [this] at hcast
    exact ENat.natCast_le_natCast.mp hcast
  omega

/-- **Proper closed projection lemma (`main.tex`, lines 3118–3120)**:
for a proper morphism `pr : Z → S` between integral schemes such that no proper closed subset
of `Z` maps onto `S` (`hgen_fin`: e.g. a dominant generically finite morphism of integral
surfaces, where `dim (pr '' C) ≤ dim C ≤ 1 < 2 = dim S`), the image `pr '' Z_W` of any proper
closed subset `Z_W ⊊ Z` is proper closed (`IsClosed (pr '' Z_W)` and `pr '' Z_W ≠ Set.univ`). -/
theorem image_proper_closed_ne_univ {Z S : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsIntegral S]
    (pr : Z ⟶ S) [IsProper pr]
    (hgen_fin : ∀ C : Set Z, C.Nonempty → IsClosed C → C ≠ Set.univ → pr '' C ≠ Set.univ)
    {Z_W : Set Z} (hZ_closed : IsClosed Z_W) (hZ_ne : Z_W ≠ Set.univ) :
    IsClosed (pr '' Z_W) ∧ pr '' Z_W ≠ Set.univ := by
  refine ⟨pr.isClosedMap Z_W hZ_closed, ?_⟩
  intro himg
  have hgen_mem : genericPoint S ∈ pr '' Z_W := by
    rw [himg]; trivial
  obtain ⟨z, hz_ZW, hz_eq⟩ := hgen_mem
  let C : Set Z := closure {z}
  have hC_nonempty : C.Nonempty := ⟨z, subset_closure rfl⟩
  have hC_closed : IsClosed C := isClosed_closure
  have hC_sub : C ⊆ Z_W := closure_minimal (Set.singleton_subset_iff.mpr hz_ZW) hZ_closed
  have hC_ne : C ≠ Set.univ := fun h => hZ_ne (Set.Subset.antisymm (Set.subset_univ _) (h ▸ hC_sub))
  have hC_img : pr '' C = Set.univ := by
    have h1 : IsClosed (pr '' C) := pr.isClosedMap C hC_closed
    have h2 : genericPoint S ∈ pr '' C := ⟨z, subset_closure rfl, hz_eq⟩
    have hcl_eq : closure ({genericPoint S} : Set S) = Set.univ := genericPoint_spec S
    exact Set.Subset.antisymm (Set.subset_univ _)
      (hcl_eq ▸ closure_minimal (Set.singleton_subset_iff.mpr h2) h1)
  exact hgen_fin C hC_nonempty hC_closed hC_ne hC_img

/-- **Dimension-form of the proper closed projection lemma (`main.tex`, lines 3118–3120)**:
combining `topologicalKrullDim_lt_of_proper_closed` with the scheme dimension inequality
`dim (pr '' C) ≤ dim C` (`hdim_img`) shows that any proper morphism `pr : Z → S` of integral
schemes with `dim Z ≤ dim S` and `dim Z ≠ ⊤` maps every proper closed subset to a proper closed
subset. -/
theorem image_proper_closed_ne_univ_of_krull {Z S : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsIntegral S]
    (pr : Z ⟶ S) [IsProper pr]
    (hdim : topologicalKrullDim Z ≤ topologicalKrullDim S)
    (hdim_ne_top : topologicalKrullDim Z ≠ ⊤)
    (hdim_img : ∀ C : Set Z, IsClosed C → topologicalKrullDim (pr '' C) ≤ topologicalKrullDim C)
    {Z_W : Set Z} (hZ_closed : IsClosed Z_W) (hZ_ne : Z_W ≠ Set.univ) :
    IsClosed (pr '' Z_W) ∧ pr '' Z_W ≠ Set.univ := by
  refine ⟨pr.isClosedMap Z_W hZ_closed, ?_⟩
  intro himg
  have hgen_mem : genericPoint S ∈ pr '' Z_W := by
    rw [himg]; trivial
  obtain ⟨z, hz_ZW, hz_eq⟩ := hgen_mem
  let C : Set Z := closure {z}
  have hC_closed : IsClosed C := isClosed_closure
  have hC_sub : C ⊆ Z_W := closure_minimal (Set.singleton_subset_iff.mpr hz_ZW) hZ_closed
  have hC_ne : C ≠ Set.univ := fun h => hZ_ne (Set.Subset.antisymm (Set.subset_univ _) (h ▸ hC_sub))
  have hC_img : pr '' C = Set.univ := by
    have h1 : IsClosed (pr '' C) := pr.isClosedMap C hC_closed
    have h2 : genericPoint S ∈ pr '' C := ⟨z, subset_closure rfl, hz_eq⟩
    have hcl_eq : closure ({genericPoint S} : Set S) = Set.univ := genericPoint_spec S
    exact Set.Subset.antisymm (Set.subset_univ _)
      (hcl_eq ▸ closure_minimal (Set.singleton_subset_iff.mpr h2) h1)
  have hC_irred : IsIrreducible C := isIrreducible_singleton.closure (s := {z})
  have hC_lt_Z : topologicalKrullDim C < topologicalKrullDim Z :=
    topologicalKrullDim_lt_of_proper_closed hdim_ne_top hC_irred hC_closed hC_ne
  have hS_le_C : topologicalKrullDim S ≤ topologicalKrullDim (pr '' C) := by
    unfold topologicalKrullDim
    let e : TopologicalSpace.IrreducibleCloseds S →
        TopologicalSpace.IrreducibleCloseds (pr '' C) := fun K =>
      ⟨Subtype.val ⁻¹' K.1,
        by
          obtain ⟨s₀, hs₀⟩ := K.2.1
          have hs₀' : s₀ ∈ pr '' C := by rw [hC_img]; trivial
          refine ⟨⟨⟨s₀, hs₀'⟩, hs₀⟩, ?_⟩
          intro U V hU hV hUc hVc
          obtain ⟨tU, htU_open, htU_eq⟩ := isOpen_induced_iff.mp hU
          obtain ⟨tV, htV_open, htV_eq⟩ := isOpen_induced_iff.mp hV
          obtain ⟨u, huK, huU⟩ := hUc
          obtain ⟨v, hvK, hvV⟩ := hVc
          have hu_tU : u.1 ∈ K.1 ∩ tU := ⟨huK, by rw [← Set.mem_preimage, htU_eq]; exact huU⟩
          have hv_tV : v.1 ∈ K.1 ∩ tV := ⟨hvK, by rw [← Set.mem_preimage, htV_eq]; exact hvV⟩
          obtain ⟨x, hxK, hxUV⟩ := K.2.2 tU tV htU_open htV_open ⟨u.1, hu_tU⟩ ⟨v.1, hv_tV⟩
          exact ⟨⟨x, by rw [hC_img]; trivial⟩, hxK, by rw [← htU_eq]; exact hxUV.1,
            by rw [← htV_eq]; exact hxUV.2⟩,
        K.3.preimage continuous_subtype_val⟩
    have he : StrictMono e := fun K₁ K₂ hlt => by
      refine lt_of_le_of_ne (fun x hx => hlt.le hx) fun heq => hlt.ne ?_
      ext x
      have hcar : (e K₁).1 = (e K₂).1 := congrArg TopologicalSpace.IrreducibleCloseds.carrier heq
      constructor
      · intro hx
        have h1 : (⟨x, by rw [hC_img]; trivial⟩ : {y : S // y ∈ pr '' C}) ∈ (e K₁).1 := hx
        rw [hcar] at h1
        exact h1
      · intro hx
        have h2 : (⟨x, by rw [hC_img]; trivial⟩ : {y : S // y ∈ pr '' C}) ∈ (e K₂).1 := hx
        rw [← hcar] at h2
        exact h2
    exact krullDim_le_of_strictMono_aux e he
  have hS_lt_Z : topologicalKrullDim S < topologicalKrullDim Z :=
    lt_of_le_of_lt (hS_le_C.trans (hdim_img C hC_closed)) hC_lt_Z
  exact not_lt_of_ge hdim hS_lt_Z

/-- **Exterior tensor product degree bound (`main.tex`, lines 3116–3118)**:
for a configuration component with `r ≥ 1` ordered coordinates and exterior tensor product
polarization `H_Z = ⨂_{j=1}^r pr_j^* H`, the degree on a splitting curve `T` satisfies
`deg_T(ψ^* H_Z) = ∑ j, deg_T(pr_j^* H) ≥ deg_T(pr_1^* H) = D_i`. -/
theorem exterior_product_degree_ge_first {r : ℕ} (hr : 0 < r) (d : Fin r → ℝ)
    (hd_pos : ∀ j, 0 < d j) :
    d ⟨0, hr⟩ ≤ ∑ j : Fin r, d j :=
  Finset.single_le_sum (f := d) (fun j _ => (hd_pos j).le) (Finset.mem_univ (⟨0, hr⟩ : Fin r))

/-- **General-type `(A)` bound for a single configuration component (`main.tex`, lines 3116–3123)**:
if a configuration component `Z` satisfies `(A)` with constants `b_Z > 0` and bad index set `Bad`
(corresponding to the finitely many curves `C_i` lying in the projection of the proper closed
exceptional set `Z_W`), then for every `i` with `¬ Bad i`, `m_i ≤ δ^l`, and
`2 g(T_i) - 2 ≤ 2 m_i (m_i!)` (`eq:splitgeneral`), the degree `D_i` is bounded by
`(2 * δ^l * (δ^l)!) / b_Z`. -/
theorem config_bounded_degrees_of_gt {δ l : ℕ} {bZ : ℝ} (hbZ : 0 < bZ)
    {D : ℕ → ℝ} {m : ℕ → ℕ} {gT : ℕ → ℤ} {Bad : ℕ → Prop}
    (hA : ∀ i, ¬ Bad i → bZ * D i ≤ 2 * (gT i : ℝ) - 2)
    (hm_le : ∀ i, m i ≤ δ ^ l)
    (hRH : ∀ i, 2 * (gT i : ℝ) - 2 ≤ 2 * (m i : ℝ) * ((m i).factorial : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ¬ Bad i → D i ≤ M := by
  refine ⟨(2 * (δ : ℝ) ^ l * ((δ ^ l).factorial : ℝ)) / bZ, by positivity, fun i hgood => ?_⟩
  have h1 : bZ * D i ≤ 2 * (gT i : ℝ) - 2 := hA i hgood
  have hm_r : (m i : ℝ) ≤ (δ : ℝ) ^ l := by exact_mod_cast hm_le i
  have hfac_le : (m i : ℝ) * ((m i).factorial : ℝ) ≤ (δ : ℝ) ^ l * ((δ ^ l).factorial : ℝ) := by
    have hfac : ((m i).factorial : ℝ) ≤ ((δ ^ l).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (hm_le i)
    exact mul_le_mul hm_r hfac (Nat.cast_nonneg _) (by positivity)
  have hRH_i := hRH i
  have h2 : 2 * (gT i : ℝ) - 2 ≤ 2 * (δ : ℝ) ^ l * ((δ ^ l).factorial : ℝ) := by linarith
  exact (le_div_iff₀ hbZ).mpr (by linarith)

/-- **Union of finitely many general-type configuration components yields bounded degrees
(`main.tex`, lines 3120–3122)**:
for fixed `l`, if there are only finitely many configuration components `c ∈ Fin K` giving
surfaces of general type, each with its own finite bad index set `Bad c`, then the total set of
indices `i` where `C_i` maps to a general-type configuration component has bounded `D_i`. -/
theorem finite_config_components_bounded_degrees {K : ℕ} {δ l : ℕ}
    {bZ : Fin K → ℝ} (hbZ : ∀ c, 0 < bZ c)
    {D : ℕ → ℝ} {m : ℕ → ℕ} {gT : ℕ → ℤ} {Bad : Fin K → ℕ → Prop}
    (hA : ∀ c i, ¬ Bad c i → bZ c * D i ≤ 2 * (gT i : ℝ) - 2)
    (hm_le : ∀ i, m i ≤ δ ^ l)
    (hRH : ∀ i, 2 * (gT i : ℝ) - 2 ≤ 2 * (m i : ℝ) * ((m i).factorial : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, (∃ c : Fin K, ¬ Bad c i) → D i ≤ M := by
  choose M hM_nn hM_bd using fun c => config_bounded_degrees_of_gt (hbZ c) (hA c) hm_le hRH
  let M_max : ℝ := ∑ c : Fin K, M c
  refine ⟨M_max, Finset.sum_nonneg fun c _ => hM_nn c, fun i ⟨c, hc⟩ => ?_⟩
  exact (hM_bd c i hc).trans
    (Finset.single_le_sum (fun j _ => hM_nn j) (Finset.mem_univ c))

/-- **Natural density-1 intersection lemma**:
if `S₁, S₂ : ℕ → Prop` both have natural density `1` (for every `ρ > 0`, eventually
`#{i < n | ¬ S_k i} ≤ ρ * n`), then `S₁ ∩ S₂` also has natural density `1`. -/
theorem density_one_inter {S₁ S₂ : ℕ → Prop} [DecidablePred S₁] [DecidablePred S₂]
    (h₁ : ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ S₁ i)).card ≤ ρ * (n : ℝ))
    (h₂ : ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ S₂ i)).card ≤ ρ * (n : ℝ)) :
    ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ (S₁ i ∧ S₂ i))).card ≤ ρ * (n : ℝ) := by
  intro ρ hρ
  filter_upwards [h₁ (ρ / 2) (half_pos hρ), h₂ (ρ / 2) (half_pos hρ)] with n hn₁ hn₂
  let A : Finset ℕ := (Finset.range n).filter (fun i => ¬ (S₁ i ∧ S₂ i))
  let B₁ : Finset ℕ := (Finset.range n).filter (fun i => ¬ S₁ i)
  let B₂ : Finset ℕ := (Finset.range n).filter (fun i => ¬ S₂ i)
  have hsub : A ⊆ B₁ ∪ B₂ := by
    intro i hi
    simp only [A, B₁, B₂, Finset.mem_filter, Finset.mem_union] at hi ⊢
    tauto
  have hcard : (A.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
  linarith

/-- **Density-1 set intersects every density-1 set infinitely often (`main.tex`, lines 3125–3128)**:
if `Full` (`m_{i,i+l} = δ^l`) has natural density 1 and for every `M : ℝ`, `{i | ¬ (M < D_i)}`
has natural density 0 (`lem:boundedfamily`), then for every `M : ℝ` and every `N : ℕ` there exists
`i ≥ N` with `Full i ∧ M < D i`. -/
theorem rapid_density_one_unbounded_inter {Full : ℕ → Prop} [DecidablePred Full]
    {D : ℕ → ℝ}
    (hFull : ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ Full i)).card ≤ ρ * (n : ℝ))
    (hBig : ∀ M : ℝ, ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ (M < D i))).card ≤ ρ * (n : ℝ))
    (M : ℝ) :
    ∀ N : ℕ, ∃ i ≥ N, Full i ∧ M < D i := by
  intro N
  by_contra hnone
  push Not at hnone
  let ρ : ℝ := 1 / 4
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hinter : ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ (M < D i ∧ Full i))).card ≤ ρ * (n : ℝ) := by
    filter_upwards [density_one_inter hFull (hBig M) ρ hρ_pos] with n hn
    have heq : (Finset.range n).filter (fun i => ¬ (M < D i ∧ Full i)) =
        (Finset.range n).filter (fun i => ¬ (Full i ∧ M < D i)) :=
      Finset.filter_congr fun i _ => by simp [and_comm]
    rw [heq]; exact hn
  obtain ⟨n, hn_inter, hn_gt⟩ :=
    (hinter.and (eventually_ge_atTop (2 * N + 1))).exists
  let Good : Finset ℕ := (Finset.range n).filter (fun i => M < D i ∧ Full i)
  let BadU : Finset ℕ := (Finset.range n).filter (fun i => ¬ (M < D i ∧ Full i))
  have hGood_sub : Good ⊆ Finset.range N := by
    intro i hi
    obtain ⟨hi_lt, hDi, hFi⟩ := Finset.mem_filter.mp hi
    have hi_lt' : i < n := Finset.mem_range.mp hi_lt
    refine Finset.mem_range.mpr (lt_of_not_ge fun hge => ?_)
    exact not_lt_of_ge (hnone i hge hFi) hDi
  have hGood_le : Good.card ≤ N :=
    (Finset.card_le_card hGood_sub).trans (by rw [Finset.card_range])
  have hsum_card : Good.card + BadU.card = n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hun : Good ∪ BadU = Finset.range n := by
      ext i; simp only [Good, BadU, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hun, Finset.card_range]
  have hGood_le_r : (Good.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hGood_le
  have hsum_r : (Good.card : ℝ) + (BadU.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hBad_le : (BadU.card : ℝ) ≤ ρ * (n : ℝ) := hn_inter
  have hn_real : (2 * (N : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_gt
  dsimp only [ρ] at hBad_le
  linarith

/-- **Rapid-case exclusion of general type for `W_l` (`main.tex`, lines 3125–3128)**:
fix `l : ℕ` and `δ : ℕ`. Suppose:
1. on a natural-density-1 set `Full`, `m_{i, i+l} = δ^l` (`eq:rapid`);
2. for every `M : ℝ`, `{i | ¬ (M < D_i)}` has natural density 0 (`lem:boundedfamily`);
3. on `Full`, the splitting curve `T_i` maps to a full-ordering component birational to `W_l`,
   with `2 g(T_i) - 2 ≤ 2 m_i (m_i!)` (`eq:splitgeneral`), and if `W_l` satisfies `(A)` with
   constants `b > 0`, `c > 0` (where `c` is the ratio of `L`-degree to `D_i` on `W_l → S`) and
   finite bad set `Bad` (outside which `b * (c * D_i) ≤ 2 g(T_i) - 2`),
then `False` — proving `W_l` is NOT of general type! -/
theorem rapid_W_l_contradicts_gt {δ l : ℕ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {D : ℕ → ℝ} {m : ℕ → ℕ} {gT : ℕ → ℤ} {Full Bad : ℕ → Prop} [DecidablePred Full]
    (hFull : ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ Full i)).card ≤ ρ * (n : ℝ))
    (hBig : ∀ M : ℝ, ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => ¬ (M < D i))).card ≤ ρ * (n : ℝ))
    (hm_full : ∀ i, Full i → m i = δ ^ l)
    (hRH : ∀ i, 2 * (gT i : ℝ) - 2 ≤ 2 * (m i : ℝ) * ((m i).factorial : ℝ))
    (hA : ∀ i, Full i → ¬ Bad i → b * (c * D i) ≤ 2 * (gT i : ℝ) - 2)
    (hBad_fin : {i | Bad i}.Finite) : False := by
  obtain ⟨N, hN⟩ := hBad_fin.bddAbove
  let M : ℝ := (2 * (δ : ℝ) ^ l * ((δ ^ l).factorial : ℝ)) / (b * c)
  obtain ⟨i, hiN, hFi, hDi⟩ := rapid_density_one_unbounded_inter hFull hBig M (N + 1)
  have hBi : Bad i := by
    by_contra hnotBad
    have h1 : b * c * D i ≤ 2 * (gT i : ℝ) - 2 := by
      have := hA i hFi hnotBad
      linarith
    have h2 : 2 * (gT i : ℝ) - 2 ≤ 2 * (δ : ℝ) ^ l * ((δ ^ l).factorial : ℝ) := by
      have hRH_i := hRH i
      rw [hm_full i hFi] at hRH_i
      push_cast at hRH_i
      exact hRH_i
    have hbc_pos : 0 < b * c := mul_pos hb hc
    have hDi_le : D i ≤ M := by
      dsimp only [M]
      rw [le_div_iff₀ hbc_pos]
      linarith
    linarith
  have hle : i ≤ N := hN hBi
  omega

end DML.HigherModelsOrdering
