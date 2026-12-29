module

public import RepeatedValues

/-! Select one common arithmetic ring for a relation of units.
A candidate would produce solutions escaping every finite list of
possible ratios. This result does not assume a unit-equation theorem. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Vojta.Geometry

variable (t : ArithmeticCandidate) {U : t.r.c.X.Opens}
  {B ι : Type} [CommRing B] [Algebra.FiniteType ℤ B] [Fintype ι]

theorem escaping_ratios (thin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ)
    (v : U.toScheme ⟶ Sp B) (b : ι → Bˣ) (p : ι) (α : ι → t.K)
    (relation : ∀ s : sectionsOf (U.ι ≫ t.r.c.π), (∑ i, α i * scalar v (b i) s.val) = 0)
    (varies : ∀ q, q ≠ p → ∃ x y : sectionsOf (U.ι ≫ t.r.c.π),
      scalar v (↑(b p / b q)) x.val ≠ scalar v (↑(b p / b q)) y.val) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R t.K) (_ : IsFractionRing R t.K),
      ∀ E : Set t.K, E.Finite → ∃ u : ι → Rˣ,
        (∑ i, α i * algebraMap R t.K (u i)) = 0 ∧
        ∀ q, q ≠ p → algebraMap R t.K (u p) / algebraMap R t.K (u q) ∉ E := by
  classical
  let A := sectionsOf (U.ι ≫ t.r.c.π)
  let ratio (q : ι) (s : A) := scalar v (↑(b p / b q)) s.val
  let repeated (q : ι) (i : ℕ) := ∃ r : t.K, ∃ᶠ n in atTop,
    t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier ∧
      ∃ s : A, t.evaluates n s ∧ ratio q s = r
  have sp := Sparse.finite_union (Set.toFinite {q : ι | q ≠ p}) repeated (by
    intro q hq
    obtain ⟨x,y,h⟩ := varies q hq
    exact t.sparse_scalar v (↑(b p / b q)) x y h)
  obtain ⟨i,hi,hr⟩ : ∃ i, (t.r.c.chain.layer i).carrier ⊆ U ∧
      ∀ q, q ≠ p → ¬ repeated q i := by
    by_contra! no
    apply Sparse.not_all
    apply ((t.r.c.sparse_boundary thin).union sp).mono
    intro i _
    by_cases h : (t.r.c.chain.layer i).carrier ⊆ U
    · obtain ⟨q,hq,he⟩ := no i h
      exact .inr ⟨q,hq,he⟩
    · exact .inl h
  obtain ⟨R,inst,ft,alg,frac,values⟩ := t.layer_units v i hi
  refine ⟨R,inst,ft,alg,frac,fun E he => ?_⟩
  have := he.to_subtype
  have good : ∀ᶠ n in atTop, ∀ q, q ≠ p → ∀ r : E,
      ¬ (t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier ∧
        ∃ s : A, t.evaluates n s ∧ ratio q s = r.val) := by
    apply eventually_all.mpr
    intro q
    by_cases hq : q ≠ p
    · have h : ∀ᶠ n in atTop, ∀ r : E,
          ¬ (t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier ∧
            ∃ s : A, t.evaluates n s ∧ ratio q s = r.val) :=
        eventually_all.mpr fun r => not_frequently.mp fun h => hr q hq ⟨r.val,h⟩
      exact h.mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hn => (hq hn).elim
  obtain ⟨n,hn,hg⟩ := ((t.r.c.chain.layer i).minimal.hits.and_eventually good).exists
  obtain ⟨w,φ,hw,hφ,_⟩ := values n hn
  let s : A := ⟨w,by
    rw [← Category.assoc,hw,Category.assoc,iterate_over _ _ t.r.c.over,t.r.u.property]⟩
  have hs : t.evaluates n s := by
    change U.ι (w t.r.z) = _
    rw [← Scheme.Hom.comp_apply,hw,Scheme.Hom.comp_apply,iterate_apply,t.r.point]
    rfl
  let u := fun j => Units.map φ.toMonoidHom (b j)
  have ev (a : Bˣ) : scalar v a s.val =
      algebraMap R t.K (Units.map φ.toMonoidHom a : Rˣ) := by
    change Sp.pre (w ≫ v) a = _
    rw [hφ]
    rfl
  refine ⟨u,?_,fun q hq hm => ?_⟩
  · simpa only [ev] using relation s
  · apply hg q hq ⟨_,hm⟩
    refine ⟨hn,s,hs,?_⟩
    change scalar v _ s.val = algebraMap R t.K (u p) / algebraMap R t.K (u q)
    rw [ev,map_div,div_eq_mul_inv,Units.val_mul,map_mul,map_units_inv,← div_eq_mul_inv]

end DML.ArithmeticCandidate
