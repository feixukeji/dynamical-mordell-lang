module

public import SplittingFamily
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! Factor an ordered family of maps from an integral curve through
one of the finitely many reduced components of the ordered locus. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {X T D : Scheme.{0}}

theorem finitely_many_maximal [AlgebraicGeometry.IsNoetherian T] {S : Set T}
    (hs : IsClosed S) : {t : T | Maximal (· ∈ S) t}.Finite := by
  obtain ⟨C,hfin,hcl,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  let _ := hfin.to_subtype
  let g (c : C) := (hi c c.property).genericPoint
  apply (finite_range g).subset
  intro t ht
  obtain ⟨B,hb,htb⟩ := he.le ht.1
  let b : C := ⟨B,hb⟩
  have hg : IsGenericPoint (g b) B := (hi B hb).isGenericPoint_genericPoint (hcl B hb)
  have hle : t ≤ g b := hg.specializes htb
  have hge : g b ≤ t := ht.2 (he.ge ⟨B,hb,hg.mem⟩) hle
  exact ⟨b,((show g b ⤳ t from hle).antisymm hge).eq⟩

theorem generic_distinct [X.IsSeparated] [AlgebraicGeometry.IsIntegral D]
    {r : ℕ} (z : D ⟶ T) (v : Fin r → (T ⟶ X))
    (hi : Function.Injective (fun i => z ≫ v i)) :
    z (genericPoint D) ∈ distinctSteps v := by
  intro i j hij he
  let k := equalizer.ι (v i) (v j)
  let p := pullback.fst z k
  have hp : genericPoint D ∈ range p := by
    rw [range_fst_of_isPullback (IsPullback.of_hasPullback z k)]
    exact he
  have : IsDominant p := ⟨fun x => (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure hp)⟩
  apply hij
  apply hi
  apply ext_of_isDominant p
  dsimp only
  rw [← Category.assoc,← Category.assoc,pullback.condition,Category.assoc,Category.assoc]
  exact congrArg (pullback.snd z k ≫ ·) (equalizer.condition _ _)

theorem tuple_component [X.IsSeparated] [AlgebraicGeometry.IsIntegral D]
    {f : X ⟶ X} {r l : ℕ} {g : T ⟶ X} {v : Fin r → (T ⟶ X)}
    (hv : FiberPower (morphismIterate f (l+1)) g v)
    (a : Fin r → (D ⟶ X)) (b : D ⟶ X)
    (he : ∀ i, a i ≫ morphismIterate f (l+1) = b)
    (hi : Function.Injective (fun i => a i ≫ morphismIterate f l)) :
    ∃ t : T, Maximal (· ∈ closure (distinctSteps (fun i => v i ≫ morphismIterate f l))) t ∧
      ∃ p : D ⟶ locus t, ∀ i, p ≫ incl t ≫ v i = a i := by
  obtain ⟨z,⟨_,hz⟩,_⟩ := hv.universal b a he
  let U := distinctSteps (fun i => v i ≫ morphismIterate f l)
  have h : z (genericPoint D) ∈ U := by
    apply generic_distinct
    intro i j e
    apply hi
    simpa only [← Category.assoc,hz] using e
  obtain ⟨t,hle,ht⟩ := Scheme.IdealSheafData.exists_maximal_ge
    (Z := Closeds.closure U) (show z (genericPoint D) ∈ Closeds.closure U from subset_closure h)
  have sub : range z ⊆ closure {t} := by
    rintro _ ⟨w,rfl⟩
    exact specializes_iff_mem_closure.mp ((show t ⤳ z (genericPoint D) from hle).trans
      ((genericPoint_specializes w).map z.continuous))
  obtain ⟨p,hp⟩ := factor_locus z t sub
  exact ⟨t,ht,p,fun i => by rw [← Category.assoc,hp,hz]⟩

end DML.Ramification
