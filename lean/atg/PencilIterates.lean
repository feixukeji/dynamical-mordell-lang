import DivisorialPencil

/-! A rational first integral up to a nonconstant base action on any
positive iterate suffices for scheme DML when there is no invariant
curve. No hypothesis about the base map being non-PCF is needed. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open DML.Graph DML.Extension
variable [IsAlgClosed K] [CharZero K] {f : space K ⟶ space K}
    [IsDominant f] [IsFinite f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hn : ¬ InvariantCurve f)
include hf hd hp hn

theorem parameter_pencil (t : Parameter f) :
    ∃ q : space K, IsClosed {q} ∧ Pencil f q d := by
  have := IsProjective.isProper (base K)
  have := QuasiCompact.compactSpace_of_compactSpace (base K)
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := space K))
  obtain ⟨v,hv⟩ := Axes.exists_centered x hx
  obtain ⟨G⟩ := forms_of_polarization hv f hp
  obtain ⟨T⟩ := t.preserved G hf hv
  exact pencil_of_preserved hf hd hp hn T

theorem parameter_field (t : Parameter f) : FieldDML (base K) f hf := by
  obtain ⟨q,hq,h⟩ := parameter_pencil hf hd hp hn t
  exact preserved_pencil_field f hf hd hp hq h (no_lines_of_no_curve f hn)

theorem no_parameter_iterate (hb : ¬ SchemeDML f) (n : ℕ) (hn' : 0 < n) :
    letI := iterate_dominant f n
    IsEmpty (Parameter (morphismIterate f n)) := by
  have := iterate_dominant f n
  have h := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [h.rdim,h.rdim])
  have := (finite_flat_iterate f n).1
  refine ⟨fun t => failure_power f hb hn' ?_⟩
  exact FieldDML.to_scheme _ _ _ (parameter_field (iterate_over f _ hf n)
    (one_lt_pow₀ hd hn'.ne') (polarized_iterate f hp n)
    (fun hi => hn (invariantCurve_of_iterate f n hn' hi)) t)

theorem no_eigen_iterate (hb : ¬ SchemeDML f) (n : ℕ) (hn' : 0 < n)
    {p : space K} {u : Axes K} (hc : u.Centered p) (hfix : morphismIterate f n p = p) :
    letI := iterate_dominant f n
    ¬ EigenInput (morphismIterate f n) u (d^n) := by
  have := iterate_dominant f n
  intro hv
  rcases invariant_alternative hc (iterate_over f _ hf n) hfix (one_lt_pow₀ hd hn'.ne')
    (polarized_iterate f hp n) hv with h|ht
  · exact hn (invariantCurve_of_iterate f n hn' h)
  obtain ⟨t⟩ := ht
  exact (no_parameter_iterate hf hd hp hn hb n hn').false t

end DML.ProjectivePlane
