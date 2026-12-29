import LineChainObstruction

/-! A periodic excess in the ambient degree forces a periodic
critical point for the actual restriction to the invariant line. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)

omit [IsAlgClosed K] [CharZero K] in
theorem etale_return {X : Scheme.{0}} (u : X ⟶ X)
    (hu : ∀ y : X, ∀ n : ℕ, 0 < n → (⇑u)^[n] y = y → u.EtaleAt y)
    {x : X} {a : ℕ} (ha : 0 < a) (hx : (⇑u)^[a] x = x) (n : ℕ) :
    (morphismIterate u n).EtaleAt x := by
  induction n with
  | zero => rw [morphismIterate]; exact Scheme.Hom.etaleAt _ _
  | succ n ih =>
    rw [morphismIterate]
    refine ih.comp (hu _ a ha ?_)
    rw [iterate_apply,← iterate_add_apply,Nat.add_comm,iterate_add_apply,hx]

include hf hp hl

theorem excess_critical (u : source K ⟶ source K) (he : u ≫ l.incl = l.incl ≫ f)
    (hb : PeriodicExcess f l d) :
    ∃ y : source K, IsClosed {y} ∧ ¬ u.EtaleAt y ∧
      ∃ n : ℕ, 0 < n ∧ (⇑u)^[n] y = y := by
  obtain ⟨_,n,⟨x,rfl⟩,hx,hn,hfix,hlen⟩ := hb
  have := l.closed_immersion
  have hc := IntegralFibers.reflects_closed l.incl x hx
  have hu : (⇑u)^[n] x = x := by
    apply l.incl.isEmbedding.injective
    rw [← iterate_apply,← Scheme.Hom.comp_apply,iterate_compatible _ he,
      Scheme.Hom.comp_apply,hfix]
  have : IsFinite (morphismIterate f n) := by
    clear hfix hu hn hlen
    induction n with
    | zero => rw [morphismIterate]; infer_instance
    | succ n ih => rw [morphismIterate]; infer_instance
  have := iterate_dominant f n
  have hn' : ¬ (morphismIterate u n).EtaleAt x := by
    intro h
    exact hlen.not_ge (line_etale_bound (iterate_over f _ hf n) (polarized_iterate f hp n) l
      (line_invariant_iterate l f hl n) _ (iterate_compatible _ he n) x h)
  have := Line.integral_source K
  have : IsFinite u := by
    have : IsFinite (u ≫ l.incl) := by rw [he]; infer_instance
    exact IsFinite.of_comp u l.incl
  have hcl (k : ℕ) : IsClosed {(⇑u)^[k] x} := by
    induction k with
    | zero => exact hc
    | succ k ih => rw [iterate_succ_apply']; simpa using u.isClosedMap _ ih
  by_contra h
  apply hn'
  clear hfix hlen
  suffices ∀ k, (morphismIterate u k).EtaleAt x from this n
  intro k
  induction k with
  | zero => rw [morphismIterate]; exact Scheme.Hom.etaleAt _ _
  | succ k ih =>
    rw [morphismIterate]
    apply ih.comp
    rw [iterate_apply]
    exact of_not_not fun hb => h ⟨_,hcl k,hb,n,hn,by
      rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,hu]⟩

end DML.ProjectivePlane
