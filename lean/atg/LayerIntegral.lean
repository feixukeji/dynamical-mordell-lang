module

public import AdmissibleImage

/-! For every layer lying in the domain of a map to a projective
pair, its visits give an admissible family in the target complement.
The arithmetic model may depend on the layer. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry

theorem layer_family (t : ArithmeticCandidate) (i : ℕ) :
    ∃ (C : Scheme.{0}) (k : C ⟶ t.r.c.X), IsClosedImmersion k ∧
      range k = (t.r.c.chain.layer i).carrier ∧ AlgebraicGeometry.IsIntegral C ∧
      IsQuasiProjective (k ≫ t.r.c.π) ∧ GeometricallyIntegral (k ≫ t.r.c.π) ∧
      topologicalKrullDim C = 1 ∧
      ∀ {Y : Scheme.{0}} (ρ : Y ⟶ Sp t.K) (v : C ⟶ Y), v ≫ ρ = k ≫ t.r.c.π →
        ∀ {D : Set Y}, (∀ x, v x ∉ D) →
        ∃ P : Set (Sp t.K ⟶ Y), Lang.Admissible ρ D P ∧
          ∀ n, t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier →
            ∃ s : sectionsOf (k ≫ t.r.c.π), k (s.val t.r.z) = t.r.c.orb n ∧ s.val ≫ v ∈ P := by
  let c := t.r.c
  let L := c.chain.layer i
  obtain ⟨C,k,hk,hr,hi,hqp,hg,hdim,hlift⟩ := c.visit_curve t.r.u t.r.z t.r.point i
  refine ⟨C,k,hk,hr,hi,hqp,hg,hdim,fun {_} ρ v hρ {_} avoid => ?_⟩
  let N := {n : ℕ // c.orb n ∈ L.carrier}
  choose s hs using fun n : N => hlift n.val n.property
  let val (n : N) := (s n).val ≫ v
  have hval (n : N) : val n ≫ ρ = 𝟙 _ := by
    change ((s n).val ≫ v) ≫ ρ = _
    rw [Category.assoc,hρ]
    exact (s n).property
  refine ⟨range val,⟨?_,Or.inr ?_⟩,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact hval n
  · obtain ⟨M⟩ := t.has_model
    obtain ⟨R,inst,ft,alg,frac,b,_,hb,_,_⟩ :=
      shrink_arithmetic_open M.e M.generic t.r.z ⊤ trivial
    obtain ⟨j,a,sq,ha,_⟩ := M.restrict b hb
    let m := pullback.snd M.w b
    have : IsSFT m := inferInstanceAs (IsSFT (pullback.snd M.w b))
    have := Algebra.FiniteType.isNoetherianRing ℤ R
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType m
    have pb := curve_model sq k
    refine ⟨R,inst,ft,alg,frac,_,(k ≫ j).imageι ≫ m,inferInstance,inferInstance,
      C,(k ≫ j).toImage,v,by rw [hρ]; exact pb,avoid,?_⟩
    rintro _ ⟨n,rfl⟩
    have hseq : (s n).val ≫ k = t.r.u.val ≫ morphismIterate c.f n.val := by
      refine equal_on_sections c.π _ _ ?_ ?_ t.r.z ?_
      · rw [Category.assoc]; exact (s n).property
      · rw [Category.assoc,iterate_over c.f _ c.over]; exact t.r.u.property
      · rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,iterate_apply,t.r.point,hs]
    have hcomp : Sp.map (algebraMap R t.K) ≫ (a n.val).val = (s n).val ≫ k ≫ j := by
      rw [ha,← Category.assoc (s n).val,hseq,Category.assoc]
    obtain ⟨w,_,hw⟩ := visiting_section k (a n.val) (s n).val hcomp
    exact ⟨w.val,(s n).val,w.property,hw.symm,rfl⟩
  · intro n h
    exact ⟨s ⟨n,h⟩,hs _,mem_range_self (f := val) ⟨n,h⟩⟩

variable (t : ArithmeticCandidate) {Y : Scheme.{0}} {U : t.r.c.X.Opens}
  (ρ : Y ⟶ Sp t.K) (v : U.toScheme ⟶ Y) (hv : v ≫ ρ = U.ι ≫ t.r.c.π)
  {D : Set Y} (avoid : ∀ x, v x ∉ D)
include hv avoid

theorem layer_admissible (i : ℕ) (sub : (t.r.c.chain.layer i).carrier ⊆ U) :
    ∃ P : Set (Sp t.K ⟶ Y), Lang.Admissible ρ D P ∧
      ∀ n (h : t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier),
        ∃ x ∈ P, x t.r.z = v ⟨_,sub h⟩ := by
  let c := t.r.c
  obtain ⟨C,k,_,hr,_,_,_,_,family⟩ := t.layer_family i
  have hsub : range k ⊆ range U.ι := by rw [U.range_ι,hr]; exact sub
  let d := IsOpenImmersion.lift U.ι k hsub
  have hd : d ≫ U.ι = k := IsOpenImmersion.lift_fac ..
  have hρ : (d ≫ v) ≫ ρ = k ≫ c.π := by rw [Category.assoc,hv,← Category.assoc,hd]
  obtain ⟨P,hP,hit⟩ := family ρ (d ≫ v) hρ (fun x => avoid (d x))
  refine ⟨P,hP,fun n h => ?_⟩
  obtain ⟨w,hw,hs⟩ := hit n h
  have he : d (w.val t.r.z) = (⟨_,sub h⟩ : U.toScheme) := by
    apply U.ι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hd]
    exact hw
  exact ⟨_,hs,congrArg v he⟩

end DML.ArithmeticCandidate
