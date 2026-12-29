module

public import LayerIntegral

/-! For every layer wholly in the domain, either the map is constant
along the layer, or the layer maps inside the same exceptional set.
Only finitely many different layers can be in a fixed proper closed set. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Set Order
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {Y : Scheme.{0}}

theorem Candidate.finite_contained (c : Candidate K) {T : Set c.X} (ht : IsClosed T)
    (hn : T ≠ univ) : {i | (c.chain.layer i).carrier ⊆ T}.Finite := by
  have := qp_noetherian c.π
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible ht
  apply (hs.preimage c.different.injOn).subset
  intro i (h : (c.chain.layer i).carrier ⊆ T)
  let L := (c.chain.layer i).closed
  have hg := L.isIrreducible.isGenericPoint_genericPoint L.isClosed
  obtain ⟨A,hA,hx⟩ := he.le (h hg.mem)
  let Z : IrreducibleCloseds c.X := ⟨A,hi _ hA,hc _ hA⟩
  have hl : L ≤ Z := by
    change (L : Set c.X) ⊆ A
    rw [← hg.def]
    exact closure_minimal (singleton_subset_iff.mpr hx) (hc _ hA)
  have eq : L = Z := by
    apply hl.eq_or_lt.resolve_right
    intro hlt
    have h2 := height_add_one_le hlt
    rw [show height L = 1 from c.curves i] at h2
    let W : IrreducibleCloseds c.X := ⟨univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
    have hz := maximal_surface c.dim.le h2 (T := W) (subset_univ _)
    apply hn
    apply eq_univ_of_univ_subset
    exact (show (W : Set c.X) ⊆ (Z : Set c.X) from hz.ge).trans
      ((subset_sUnion_of_mem hA).trans he.ge)
  change (L : Set c.X) ∈ S
  rw [eq]
  exact hA

def away {X : Scheme.{0}} {U : X.Opens} (v : U.toScheme ⟶ Y) (T : Set Y) : Set X :=
  (U.ι '' (v ⁻¹' Tᶜ))ᶜ

theorem away_closed {X : Scheme.{0}} {U : X.Opens} (v : U.toScheme ⟶ Y)
    {T : Set Y} (h : IsClosed T) : IsClosed (away v T) :=
  (U.ι.isOpenMap _ (h.isOpen_compl.preimage v.continuous)).isClosed_compl

theorem away_iff {X : Scheme.{0}} {U : X.Opens} (v : U.toScheme ⟶ Y) (T : Set Y)
    (w : U.toScheme) : U.ι w ∈ away v T ↔ v w ∈ T := by
  constructor
  · intro h
    exact not_not.mp fun hw => h ⟨w,hw,rfl⟩
  · rintro h ⟨a,ha,eq⟩
    exact ha (show v a ∈ T from (U.ι.isEmbedding.injective eq).symm ▸ h)

namespace ArithmeticCandidate
variable (t : ArithmeticCandidate) {U : t.r.c.X.Opens}
    (ρ : Y ⟶ Sp t.K) [IsProjective ρ] [GeometricallyIntegral ρ]
    (v : U.toScheme ⟶ Y) (hv : v ≫ ρ = U.ι ≫ t.r.c.π)
    {D : Set Y} (hD : IsClosed D) (hne : D ≠ univ) (hg : GeomLogGeneral ρ D)
    (avoid : ∀ x, v x ∉ D)
include hv hD hne hg avoid

theorem layer_alternative (i : ℕ) (sub : (t.r.c.chain.layer i).carrier ⊆ U) :
    Vertical v (t.r.c.chain.layer i).carrier ∨
    (t.r.c.chain.layer i).carrier ⊆ away v (exceptional ρ D) := by
  let c := t.r.c
  let L := c.chain.layer i
  let E := exceptional ρ D
  have := IsProjective.isProper ρ
  obtain ⟨P,hP,hit⟩ := t.layer_admissible ρ v hv avoid i sub
  let H := {y : Y | y ∉ E ∧ ∃ x ∈ P, x t.r.z = y}
  have hf : H.Finite := finite_admissible_values t.fg ρ hD hne hg hP t.r.z
  have entire (T : Set Y) (ht : IsClosed T) (hh : Often c.f c.x (L.carrier ∩ away v T)) :
      L.carrier ⊆ away v T :=
    (L.minimal.small _ (L.minimal.closed.inter (away_closed _ ht)) inter_subset_left hh).trans
      inter_subset_right
  by_cases h : Often c.f c.x (L.carrier ∩ away v E)
  · exact Or.inr (entire E ((exceptional_valid ρ hD hne).props hg).closed h)
  left
  have many : ∃ᶠ n in atTop, ∃ y : H, c.orb n ∈ L.carrier ∩ away v {y.val} := by
    apply (L.minimal.hits.and_eventually (not_frequently.mp h)).mono
    rintro n ⟨hn,hnot⟩
    let w : U.toScheme := ⟨_,sub hn⟩
    have ho : v w ∉ E := fun he => hnot ⟨hn,(away_iff v E w).mpr he⟩
    exact ⟨⟨v w,ho,hit n hn⟩,hn,(away_iff v {v w} w).mpr rfl⟩
  have := hf.to_subtype
  obtain ⟨y,hy⟩ : ∃ y : H, Often c.f c.x (L.carrier ∩ away v {y.val}) := by
    by_contra! hno
    exact many ((eventually_all.mpr (fun y => not_frequently.mp (hno y))).mono
      fun _ hn ⟨y,he⟩ => hn y he)
  obtain ⟨x,hx,hval⟩ := y.property.2
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id ρ x (hP.rational x hx)
  have hclosed : IsClosed {y.val} := by
    have eq : range x = {y.val} := by
      ext w
      constructor
      · rintro ⟨z,rfl⟩
        rw [Subsingleton.elim z t.r.z,hval]
        exact rfl
      · rintro rfl
        exact ⟨_,hval⟩
    rw [← eq]
    exact x.isClosedMap.isClosed_range
  have he := entire _ hclosed hy
  intro a b ha hb
  exact (show v a = y.val from (away_iff _ _ _).mp (he ha)).trans
    (show v b = y.val from (away_iff _ _ _).mp (he hb)).symm

end ArithmeticCandidate
end DML
