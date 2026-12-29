module

public import LayerValues

/-! Exclude nonconstant maps to the good part of a logarithmic
general-type target, even on an open which contains all but a
sparse set of layers. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Vojta.Geometry

theorem Sparse.of_finite {A : ℕ → Prop} (h : {n | A n}.Finite) : Sparse A := by
  have he := h.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at he
  exact of_separated fun _ _ => he.mono fun _ hn hh => (hn hh).elim

namespace ArithmeticCandidate
variable (t : ArithmeticCandidate) {Y : Scheme.{0}} {U : t.r.c.X.Opens}
    (ρ : Y ⟶ Sp t.K) [IsProjective ρ] [GeometricallyIntegral ρ]
    (v : U.toScheme ⟶ Y) (hv : v ≫ ρ = U.ι ≫ t.r.c.π)
    {D : Set Y} (hD : IsClosed D) (hne : D ≠ univ) (hg : GeomLogGeneral ρ D)
    (avoid : ∀ x, v x ∉ D)
include hv hD hne hg avoid

theorem log_target (domain : Sparse (fun i => ¬ (t.r.c.chain.layer i).carrier ⊆ U))
    (nc : ¬ Vertical v univ) : range v ⊆ exceptional ρ D := by
  have := IsProjective.isProper ρ
  have ep := (exceptional_valid ρ hD hne).props hg
  rintro _ ⟨w,rfl⟩
  by_contra hw
  have hn : away v (exceptional ρ D) ≠ univ :=
    fun h => hw ((away_iff _ _ w).mp (h.ge (mem_univ _)))
  have finite := t.r.c.finite_contained (away_closed v ep.closed) hn
  have vert := t.r.c.sparse_vertical t.r.u t.r.z t.r.point ρ v hv nc
  apply Sparse.not_all
  apply (domain.union (vert.union (Sparse.of_finite finite))).mono
  intro i _
  by_cases hi : (t.r.c.chain.layer i).carrier ⊆ U
  · exact Or.inr (t.layer_alternative ρ v hv hD hne hg avoid i hi)
  · exact Or.inl hi

theorem no_dominant_log_target [IsDominant v] [Nontrivial Y]
    (domain : Sparse (fun i => ¬ (t.r.c.chain.layer i).carrier ⊆ U)) : False := by
  have := IsProjective.isProper ρ
  have ep := (exceptional_valid ρ hD hne).props hg
  have nc : ¬ Vertical v univ := by
    intro hc
    obtain ⟨i,hi⟩ := (Sparse.frequently (A := fun i => (t.r.c.chain.layer i).carrier ⊆ U)
      (fun bad => Sparse.not_all ((domain.union bad).mono
        fun _ _ => or_iff_not_imp_left.mpr not_not.mp))).exists
    obtain ⟨n,hn⟩ := (t.r.c.chain.layer i).minimal.hits.exists
    let w : U.toScheme := ⟨t.r.c.orb n,hi hn⟩
    have hs : range v ⊆ {v w} := by
      rintro _ ⟨u,rfl⟩
      exact hc u w trivial trivial
    have h := closure_minimal hs (t.r.c.value_closed t.r.u t.r.z t.r.point ρ v hv n (hi hn))
    rw [v.denseRange.closure_range] at h
    obtain ⟨y,hy⟩ := exists_ne (v w)
    exact hy (h (mem_univ y))
  have h := closure_minimal (t.log_target ρ v hv hD hne hg avoid domain nc) ep.closed
  rw [v.denseRange.closure_range] at h
  exact ep.ne_univ (eq_univ_of_univ_subset h)

end ArithmeticCandidate
end DML
