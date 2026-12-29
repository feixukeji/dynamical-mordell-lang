module

public import DML.Restriction
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Vojta.Noetherian
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic

/-! Precise scheme-point formulation of Theorem 1.1 and the remaining
dense integral case. Neither proposition is postulated here. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Filter Order

def QuasiProjectiveDML (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
    topologicalKrullDim X ≤ 2 → ∀ f : X ⟶ X, f ≫ π = π → SchemeDML f

/-- It suffices to rule out infinitely many hits on a single irreducible
curve of a dominant self-morphism when every time class is dense. -/
def DenseCurveExclusion (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsQuasiProjective π], topologicalKrullDim X ≤ 2 →
    ∀ (f : X ⟶ X) [IsDominant f], f ≫ π = π →
    ∀ x : X, (∀ a b : ℕ, 0 < a → hull ((⇑f)^[a]) ((⇑f)^[b] x) = univ) →
      Function.Injective (fun n : ℕ => (⇑f)^[n] x) →
      ∀ C : IrreducibleCloseds X, height C = 1 → (C : Set X) ≠ univ → ¬ Often f x C

theorem qp_noetherian {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    [IsQuasiProjective π] : AlgebraicGeometry.IsNoetherian X := by
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.quasiCompact (f := π)
  exact OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π

/-- The reduction itself works over any field. Characteristic zero
is needed for the arithmetic and geometric exclusion, not for this step. -/
theorem qp_iff_dense (K : Type) [Field K] :
    QuasiProjectiveDML K ↔ DenseCurveExclusion K := by
  constructor
  · intro hall X _ π _ hd f _ hf x hx _ C _ hc ho
    obtain ⟨p,hp,hev⟩ := hall π hd f hf x C C.isClosed
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    obtain ⟨m,hm,hh⟩ := frequently_atTop.mp ho N
    apply hc
    apply eq_univ_of_univ_subset
    rw [← hx p m hp]
    apply hull_subset C.isClosed
    intro n
    rw [ap_apply]
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_right_comm]
      exact (hN _ (by omega : N ≤ p*n+m)).mpr ih
  · intro core X π _ hd f hf
    have := qp_noetherian π
    apply reduce_to_integral hd π f hf
    intro Z _ j _ hz g _ hg z hden T ht
    have := IsQuasiProjective.of_isImmersion j
    have := qp_noetherian (j ≫ π)
    by_contra hn
    have hi := Visits.injective_of_not hn
    have hs : T ⊂ hull g z := by
      have he : hull g z = univ := hden 1 0 Nat.zero_lt_one
      rw [he]
      refine ⟨subset_univ _,fun hu => hn ?_⟩
      exact ⟨1,Nat.zero_lt_one,Eventually.of_forall fun n =>
        iff_of_true (hu (mem_univ _)) (hu (mem_univ _))⟩
    have ho : Often g z T := fun h => hn (PeriodicTail.of_eventually_not h)
    obtain ⟨B,hB,hm⟩ := minimal_target ht ho
    let A : Layer g z := ⟨B,hm,ssubset_of_subset_of_ssubset hB hs⟩
    have htot : TotallyDense g z := fun a b ha => (hden a b ha).trans (hden 1 0 Nat.zero_lt_one).symm
    apply core (j ≫ π) hz g hg z hden hi A.closed (A.height_one hz g.continuous htot hi) _ hm.hits
    exact fun he => A.proper.2 ((subset_univ _).trans he.ge)

end DML
