import CriticalSpread
import WittField

/-! §12.4 at the very place selected by §12.3. Project Witt vectors
additively onto p-adic integers using the upstream finite free basis. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory IsLocalRing Set Filter Function
open OAI.NumberTheory.PadicHodge.PeriodInvariants

theorem witt_separates (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] :
    ∀ a : WittVector p k, (∀ v : WittVector p k →+ ℤ_[p], v a = 0) → a = 0 := by
  let _ := ZMod.algebra k p
  have : Module.Finite (ZMod p) k := Module.Finite.of_finite
  have : Algebra.Etale (ZMod p) k := ⟨Algebra.FormallyEtale.of_isSeparable _ _,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let _ := WittAlgebraFunctor.wittAlgebra p (ZMod p) (T := k)
  exact Stalk.separates (FiniteEtaleWittModule.basis p (ZMod p) k) (WittVector.equiv p)

namespace OrbitModel
variable {t : ArithmeticCandidate} (M : OrbitModel t)

/-- At every actual visit after the beginning of the selected cycle,
some finite depth of predecessors is missing. Even predecessors over the
whole model, without any imposed base compatibility, suffice. -/
theorem obstructed_cycle (l : ℕ) (P : ℕ → Prop)
    (hP : ∃ᶠ n in atTop, P n ∧ (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier)
    {T : Set t.r.c.X} (hT : IsClosed T) (hn : T ≠ univ) (hf : MapsTo t.r.c.f T T)
    (B : M.V.toScheme.Opens) (hB : (B : Set M.V.toScheme).Nonempty) (bound : ℕ) :
    ∃ y ∈ closedPoints M.V.toScheme, y ∈ B ∧ max 2 bound < M.prime y ∧
      ∃ (_ : Fact (M.prime y).Prime) (_ : Finite (M.residue y)),
      let W := WittVector (M.prime y) (M.residue y)
      ∃ (_ : HenselianLocalRing W) (b : Sp W ⟶ M.V.toScheme)
        (j : t.K →+* FractionRing W),
        b (closedPoint W) = y ∧
        (∀ n, Sp.map (algebraMap W (FractionRing W)) ≫ b ≫ M.point n =
          Sp.map j ≫ t.r.u.val ≫ morphismIterate t.r.c.f n ≫ M.r) ∧
        ∃ m a : ℕ, P m ∧ (⇑t.r.c.f)^[m] t.r.c.x ∈ (t.r.c.chain.layer l).carrier ∧
          0 < a ∧ (∃ i < a, ¬ M.F.SmoothAt (M.point (m+i) y)) ∧
          ∀ n ≥ m, M.point (n+a) y = M.point n y ∧ M.point n y ∉ closure (M.r '' T) ∧
            ¬ Stalk.HasPredecessors (morphismIterate M.F a) (b ≫ M.point n) := by
  obtain ⟨y,hy,hb,hbnd,fin,hp,lift,m,a,hm,hit,ha,cy⟩ :=
    M.lifted_cycle l P hP hT hn hf B hB (max 2 bound)
  let k := M.residue y
  let p := M.prime y
  let W := WittVector p k
  have : CharP k p := ringChar.charP _
  have hens := witt_henselian k p
  let π : W →+* k := WittVector.constantCoeff
  have : IsLocalHom π := ⟨fun a h => WittVector.isUnit_of_coeff_zero_ne_zero a h.ne_zero⟩
  have hπ : Surjective π := fun a => ⟨WittVector.mk p fun _ => a,rfl⟩
  have : Finite (ResidueField W) := Finite.of_injective _ (ResidueField.lift π).injective
  have hu : maximalIdeal W ^ 1 ≤ Ideal.span {(p:W)} := by
    rw [pow_one,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (WittVector.irreducible p)]
  obtain ⟨b,j,red,gen,_⟩ := M.specialize lift
  have hc := M.closed_support π b red
  have miss (n : ℕ) (hn : m ≤ n) :
      ¬ Stalk.HasPredecessors (morphismIterate M.F a) (b ≫ M.point n) := by
    obtain ⟨η,hη,hg⟩ := M.generic_support j b n (gen n)
    exact M.missing_depth ((le_max_left _ _).trans_lt hbnd) hu (witt_separates p k)
      _ η hη hg ha (M.periodic_support b hc (cy n hn).1)
  have bad := M.non_smooth_on_cycle π hπ b hc (cy m le_rfl).1 (miss m le_rfl)
  exact ⟨y,hy,hb,hbnd,hp,fin,hens,b,j,hc,gen,m,a,hm,hit,ha,bad,
    fun n h => ⟨(cy n h).1,(cy n h).2,miss n h⟩⟩

end OrbitModel

/-- A necessary condition on the generic surface. No proper forward
invariant closed set can contain all critical values. -/
theorem ArithmeticCandidate.critical_outside (t : ArithmeticCandidate)
    {T : Set t.r.c.X} (hT : IsClosed T) (hn : T ≠ univ) (hf : MapsTo t.r.c.f T T) :
    ∃ x : t.r.c.X, ¬ t.r.c.f.SmoothAt x ∧ t.r.c.f x ∉ T := by
  obtain ⟨M⟩ := t.has_model
  apply M.critical_generic
  intro B hB
  obtain ⟨y,_,hb,_,_,_,_,_,_,_,_,m,a,_,_,_,⟨i,_,hi⟩,cy⟩ :=
    M.obstructed_cycle 0 (fun _ => True)
      ((t.r.c.chain.layer 0).minimal.hits.mono fun _ h => ⟨trivial,h⟩) hT hn hf B hB 2
  refine ⟨M.point (m+i) y,?_,hi,?_⟩
  · rw [← Scheme.Hom.comp_apply,show M.point (m+i) ≫ M.w = 𝟙 _ from (M.orbit _).1]
    exact hb
  · have he : M.F (M.point (m+i) y) = M.point (m+i+1) y := by
      rw [M.point_apply,M.point_apply,iterate_succ_apply']
    rw [he]
    exact (cy _ (by omega)).2.1

end DML
