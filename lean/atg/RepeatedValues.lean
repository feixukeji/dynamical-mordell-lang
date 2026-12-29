module

public import LayerUnits

/-! A scalar function which repeats a value infinitely often on many
layers must be constant on rational points of its domain. The repeated
value is allowed to depend on the layer. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry

variable {K B : Type} [Field K] [CommRing B] {X : Scheme.{0}}
    (v : X ⟶ Sp B) (a : B) (π : X ⟶ Sp K)

def scalar (s : Sp K ⟶ X) := Sp.pre (s ≫ v) a

theorem scalar_test :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (_ : IsSeparated ρ) (u : X ⟶ Y),
      u ≫ ρ = π ∧
      ∀ (s t : sectionsOf π) (z : Sp K),
        scalar v a s.val = scalar v a t.val ↔ u (s.val z) = u (t.val z) := by
  let b := Sp.map (algebraMap ℤ (Polynomial ℤ))
  let k := Sp.map (algebraMap ℤ K)
  let e := Polynomial.eval₂RingHom (algebraMap ℤ B) a
  let w := v ≫ Sp.map e
  let u := pullback.lift w π (show w ≫ b = π ≫ k from specZIsTerminal.hom_ext _ _)
  let ρ := pullback.snd b k
  have hu : u ≫ ρ = π := pullback.lift_snd ..
  have hw : u ≫ pullback.fst b k = w := pullback.lift_fst ..
  have he (s : Sp K ⟶ X) :
      Sp.pre (s ≫ w) = (Sp.pre (s ≫ v)).comp e := by
    have h : Sp.map ((Sp.pre (s ≫ v)).comp e) = s ≫ w := by
      rw [Sp.map_comp,Sp.map_pre,Category.assoc]
    rw [← h,Sp.pre_map]
  have hx (s : Sp K ⟶ X) : Sp.pre (s ≫ w) Polynomial.X = scalar v a s := by
    rw [he,RingHom.comp_apply]
    exact congrArg (Sp.pre (s ≫ v)) (Polynomial.eval₂_X _ _)
  refine ⟨_,ρ,inferInstance,u,hu,fun s t z => ?_⟩
  constructor
  · intro h
    have eq : Sp.pre (s.val ≫ w) = Sp.pre (t.val ≫ w) := by
      refine Polynomial.ringHom_ext ?_ ((hx _).trans (h.trans (hx _).symm))
      intro n
      exact DFunLike.congr_fun (Subsingleton.elim
        ((Sp.pre (s.val ≫ w)).comp Polynomial.C) ((Sp.pre (t.val ≫ w)).comp Polynomial.C)) n
    have eq' : s.val ≫ u = t.val ≫ u := by
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,hw]
        simpa only [Sp.map_pre] using congrArg Sp.map eq
      · rw [Category.assoc,Category.assoc,hu,s.property,t.property]
    exact congrArg (fun f => f z) eq'
  · intro h
    have eq := equal_on_sections ρ (s.val ≫ u) (t.val ≫ u)
      (by rw [Category.assoc,hu,s.property]) (by rw [Category.assoc,hu,t.property]) z h
    rw [← hx,← hx,← hw,← Category.assoc,← Category.assoc t.val,eq]

namespace ArithmeticCandidate
variable (t : ArithmeticCandidate) {U : t.r.c.X.Opens}

def evaluates (n : ℕ) (s : sectionsOf (U.ι ≫ t.r.c.π)) : Prop :=
  U.ι (s.val t.r.z) = t.r.c.orb n

theorem sparse_repeated {Y : Scheme.{0}} (ρ : Y ⟶ Sp t.K) [IsSeparated ρ]
    (u : U.toScheme ⟶ Y) (hu : u ≫ ρ = U.ι ≫ t.r.c.π) (hn : ¬ Vertical u univ) :
    Sparse (fun i => ∃ y : Y, ∃ᶠ n in atTop, t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier ∧
      ∃ s : sectionsOf (U.ι ≫ t.r.c.π), t.evaluates n s ∧ u (s.val t.r.z) = y) := by
  apply (t.r.c.sparse_vertical t.r.u t.r.z t.r.point ρ u hu hn).mono
  rintro i ⟨y,h⟩
  let L := t.r.c.chain.layer i
  obtain ⟨n,_,s,_,hs⟩ := h.exists
  have : IsClosedImmersion (s.val ≫ u) := isClosedImmersion_of_comp_eq_id ρ _
    (by rw [Category.assoc,hu,s.property])
  have hc : IsClosed {y} := by
    have he : range (s.val ≫ u) = {y} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨t.r.z,by rw [Scheme.Hom.comp_apply,hs]⟩)
      rintro _ ⟨w,rfl⟩
      rw [Subsingleton.elim w t.r.z,Scheme.Hom.comp_apply,hs]
      exact rfl
    rw [← he]
    exact (s.val ≫ u).isClosedMap.isClosed_range
  have hh : Often t.r.c.f t.r.c.x (L.carrier ∩ away u {y}) := by
    apply h.mono
    rintro j ⟨hj,r,hr,eq⟩
    refine ⟨hj,?_⟩
    change t.r.c.orb j ∈ away u {y}
    unfold evaluates at hr
    rw [← hr]
    exact (away_iff u {y} (r.val t.r.z)).mpr eq
  have sub := (L.minimal.small _ (L.minimal.closed.inter (away_closed u hc))
    inter_subset_left hh).trans inter_subset_right
  intro p q hp hq
  exact (show u p = y from (away_iff _ _ _).mp (sub hp)).trans
    (show u q = y from (away_iff _ _ _).mp (sub hq)).symm

theorem sparse_scalar (v : U.toScheme ⟶ Sp B) (a : B)
    (s₁ s₂ : sectionsOf (U.ι ≫ t.r.c.π)) (hne : scalar v a s₁.val ≠ scalar v a s₂.val) :
    Sparse (fun i => ∃ r : t.K, ∃ᶠ n in atTop, t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier ∧
      ∃ s : sectionsOf (U.ι ≫ t.r.c.π), t.evaluates n s ∧ scalar v a s.val = r) := by
  obtain ⟨Y,ρ,hρ,u,hu,he⟩ := scalar_test v a (U.ι ≫ t.r.c.π)
  have hnc : ¬ Vertical u univ :=
    fun h => hne ((he s₁ s₂ t.r.z).mpr (h _ _ trivial trivial))
  apply (t.sparse_repeated ρ u hu hnc).mono
  rintro i ⟨r,h⟩
  obtain ⟨_,_,s,_,hs⟩ := h.exists
  refine ⟨u (s.val t.r.z),h.mono ?_⟩
  rintro n ⟨hn,b,hb,hb'⟩
  exact ⟨hn,b,hb,(he b s t.r.z).mp (hb'.trans hs.symm)⟩

end ArithmeticCandidate
end DML
