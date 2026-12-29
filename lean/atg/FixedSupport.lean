module

public import FiniteExceptional

/-! The support of a field-valued fixed point of a polarized surface map of weight greater than one is closed. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace
open DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem not_fixed_curve {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (x : X) (hx : height x = 1) (he : incl x ≫ f = incl x) : False := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have hpos := weight_pos x π hx ha
  have h := degree_congr (incl x ≫ π) (locus_dim x hx) (hp.pull (incl x))
  rw [map_pow, Numeric.power_degree (incl x ≫ π) (locus_dim x hx)] at h
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, he] at h
  change 0 < degree ((incl x).lineMap H) at hpos
  have hd' : (1 : ℤ) < d := by exact_mod_cast hd
  nlinarith

theorem fixed_locus_of_dominant {K : Type} [Field K] {X W : Scheme.{0}}
    (π : X ⟶ Sp K) [IsSeparated π] (f : X ⟶ X) (hf : f ≫ π = π)
    (x : X) [IsReduced (locus x)] (b : W ⟶ locus x) [IsDominant b]
    (hb : b ≫ incl x ≫ f = b ≫ incl x) : incl x ≫ f = incl x := by
  apply ext_of_isDominant_of_isSeparated π _ b
  · simpa only [Category.assoc] using hb
  · rw [Category.assoc, hf]

theorem fixed_point_not_height_one {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    (P : Sp Ω ⟶ X) (hP : P ≫ f = P) :
    height (⟨P⟩ : X.pt Ω).support ≠ 1 := by
  intro hx
  let x := (⟨P⟩ : X.pt Ω).support
  obtain ⟨b,hb⟩ := lift_locus x (⟨P⟩ : X.pt Ω) rfl
  have hb' : b.hom ≫ incl x = P := congrArg Scheme.pt.hom hb
  have hi : AlgebraicGeometry.IsIntegral (locus x) := by
    exact integral_support (Closeds.closure {x}) isIrreducible_singleton.closure
  have hdomb : IsDominant b.hom := by
    constructor
    intro y
    have he : b.hom (show Sp Ω from IsLocalRing.closedPoint Ω) = genericPoint (locus x) := by
      apply (incl x).isEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hb', locus_generic]
      rfl
    exact (genericPoint_specializes y).mem_closed isClosed_closure (subset_closure ⟨_,he⟩)
  have := IsProjective.isProper π
  have he : incl x ≫ f = incl x := fixed_locus_of_dominant π f hf x b.hom (by
    rw [← Category.assoc, hb', hP])
  exact not_fixed_curve π f ha hd hp x hx he

theorem fixed_support_closed {K Ω : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field Ω] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (y : X) (hy : height y = 1) (P : Sp Ω ⟶ X) (hP : P ≫ f = P) :
    IsClosed {(⟨P⟩ : X.pt Ω).support} := by
  let x := (⟨P⟩ : X.pt Ω).support
  change IsClosed {x}
  by_contra hc
  have hn : height x ≠ 0 := by
    intro hz
    apply hc
    apply isClosed_of_closure_subset
    intro z hz'
    have hs : x ⤳ z := specializes_iff_mem_closure.mpr hz'
    exact Set.mem_singleton_iff.mpr ((show z ⤳ x from height_eq_zero.mp hz hs).antisymm hs).eq
  have hgen : x = genericPoint X := by
    by_contra hg
    have hl : x < genericPoint X := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes _, fun h => hg
        ((show x ⤳ genericPoint X from h).antisymm (genericPoint_specializes _)).eq⟩
    have hh := height_strictMono hl (π.height_lt_top _)
    rw [generic_height dim] at hh
    have he : height x = 1 := le_antisymm
      (le_of_not_gt (fun h => hh.not_ge
        ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h)))
      (Order.one_le_iff_ne_zero.mpr hn)
    exact fixed_point_not_height_one π f hf ha hd hp P hP he
  have hdom : IsDominant P := by
    constructor
    intro z
    have he : P (show Sp Ω from IsLocalRing.closedPoint Ω) = genericPoint X := hgen
    exact (genericPoint_specializes z).mem_closed isClosed_closure (subset_closure ⟨_,he⟩)
  have := IsProjective.isProper π
  have hfi : f = 𝟙 X := by
    apply ext_of_isDominant_of_isSeparated π _ P
    · simpa using hP
    · simpa using hf
  have he : incl y ≫ f = incl y := by rw [hfi, Category.comp_id]
  exact not_fixed_curve π f ha hd hp y hy he

end DML.Extension
