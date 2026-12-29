import TranslatedDivisionLift
import UnequalDegreeProductField

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence

theorem ratPt_support_injective {K : Type} [Field K] (G : AGp (Sp K)) :
    Function.Injective (fun x : G.ratPt => x.val.support) := by
  intro x y h
  apply AGp.pt.ext
  apply Scheme.pt.ext
  have hx : x.val.hom ≫ G.alg.π = 𝟙 _ := by
    have hh := congrArg Scheme.pt.hom x.property
    change x.val.hom ≫ G.alg.π = Sp.map (RingHom.id K) at hh
    rwa [Sp.map_id] at hh
  have hy : y.val.hom ≫ G.alg.π = 𝟙 _ := by
    have hh := congrArg Scheme.pt.hom y.property
    change y.val.hom ≫ G.alg.π = Sp.map (RingHom.id K) at hh
    rwa [Sp.map_id] at hh
  exact DML.equal_on_sections G.alg.π x.val.hom y.val.hom hx hy (IsLocalRing.closedPoint K) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem finite_hom_kernel {K : Type} [Field K]
    {G H : AGp (Sp K)} (a : G ⟶ H) [IsFinite a.alg.hom] :
    Finite ((a.pt (Sp.pt (.id K))).ker) := by
  classical
  let s : (Sp K).pt K := Sp.pt (.id K)
  let z : H.pt s := 0
  let T := (⇑a.alg.hom) ⁻¹' {z.val.support}
  have ht : T.Finite := a.alg.hom.finite_preimage_singleton z.val.support
  let f : (a.pt s).ker → T := fun x => ⟨x.val.val.support, by
    change a.alg.hom x.val.val.support = z.val.support
    rw [← Scheme.pt.support_pt, AGp.alg_val]
    exact congrArg (fun y : H.pt s => y.val.support) x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact ratPt_support_injective G (congrArg Subtype.val h)
  let : Finite T := ht.to_subtype
  exact Finite.of_injective f hf

set_option backward.isDefEq.respectTransparency false in
theorem finite_hom_kernel_annihilated {K : Type} [Field K]
    {G H : AGp (Sp K)} (a : G ⟶ H) [IsFinite a.alg.hom] :
    ∃ n : ℕ, 0 < n ∧ ∀ x y : G.ratPt,
      a.pt (Sp.pt (.id K)) x = a.pt (Sp.pt (.id K)) y → n • x = n • y := by
  classical
  let s : (Sp K).pt K := Sp.pt (.id K)
  have := finite_hom_kernel a
  let L := (a.pt s).ker
  let : Fintype L := Fintype.ofFinite _
  refine ⟨Fintype.card L,Fintype.card_pos,?_⟩
  intro x y h
  have hz : x - y ∈ L := by
    change a.pt s (x-y) = 0
    rw [map_sub, h, sub_self]
  have hh : Fintype.card L • (⟨x-y,hz⟩ : L) = 0 := card_nsmul_eq_zero
  have hh' : Fintype.card L • (x-y) = 0 := congrArg Subtype.val hh
  rwa [smul_sub, sub_eq_zero] at hh'

end DML.Elliptic
