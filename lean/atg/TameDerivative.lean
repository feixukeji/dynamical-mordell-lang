module

public import CurvePositivity

/-! In a characteristic-zero smooth curve stalk, a uniformizer
derivative divides every nonunit it differentiates. This is the tame
local estimate used to control a splitting curve. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing IsDiscreteValuationRing
open OAI.NumberTheory.Vojta.Geometry

variable {R : Type} [CommRing R]

theorem Leibniz.deriv_power {D : R → R} (h : Leibniz D) (z : R) (n : ℕ) :
    D (z^(n+1)) = (n+1 : R) * z^n * D z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ z (n+1),h.mul,ih,Nat.cast_succ,pow_succ]
    ring

theorem derivative_dvd [IsDomain R] [IsDiscreteValuationRing R]
    (nat : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {D : R → R} (h : Leibniz D)
    {z : R} (hz : Irreducible z) (hu : IsUnit (D z)) (a : R) (ha : ¬ IsUnit a) :
    D a ∣ a := by
  by_cases h0 : a = 0
  · rw [h0]; exact dvd_zero _
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible h0 hz
  cases n with
  | zero => exact (ha (by simp)).elim
  | succ n =>
    have e : D ((u:R) * z^(n+1)) =
        ((u:R) * ((n:R)+1) * D z + z * D u) * z^n := by
      rw [h.mul,h.deriv_power,pow_succ]
      ring
    have hn : IsUnit ((n:R)+1) := by simpa using nat (n+1) (by omega)
    have hunit := (u.isUnit.mul hn).mul hu
    have hsum : IsUnit ((u:R) * ((n:R)+1) * D z + z * D u) :=
      (isUnit_or_isUnit_of_isUnit_add (a := (u:R) * ((n:R)+1) * D z + z * D u)
        (b := -(z * D u)) (by simpa using hunit)).resolve_right
          (fun h' => hz.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right z _) (by simpa only [neg_neg] using h'.neg)))
    rw [e,pow_succ, mul_comm (z^n),← mul_assoc]
    exact mul_dvd_mul hsum.dvd (dvd_refl _)

variable {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}
    {π : X ⟶ Sp K} {q : Y ⟶ Sp K} (h : SmoothN π 1) (w : SmoothN q 1)

theorem curve_parameter (y : Y) (hy : IsClosed {y}) (w : SmoothN q 1) :
    ∃ z : Fin 1 → Y.Os y, q.Chart y z ∧ maximalIdeal (Y.Os y) = Ideal.span {z 0} := by
  obtain ⟨z,hz,he⟩ := closed_chart w y hy
  have hr : Set.range z = {z 0} := by
    ext a
    simp only [Set.mem_range,Fin.exists_fin_one,Set.mem_singleton_iff,eq_comm]
  exact ⟨z,hz,he.trans (congrArg Ideal.span hr)⟩

theorem jacobian_dvd_nonunit [AlgebraicGeometry.IsIntegral Y] (p : Y ⟶ X)
    (hp : p ≫ π = q) (y : Y) (hy : IsClosed {y}) (hx : IsClosed {p y})
    (a : X.Os (p y)) (ha : ¬ IsUnit a) :
    h.jacobian w hp y ∣ p.mapOs y a := by
  have := w.smooth
  have := q.isRegularLocalRing y
  have e := q.rdim_eq y
  rw [w.rdim,height_zero_of_closed hy,zero_add,Scheme.coheight_of_regular] at e
  have := dvr_of_embedding_dim (Y.Os y) (by exact_mod_cast e.symm)
  obtain ⟨z,hz,he⟩ := curve_parameter y hy w
  obtain ⟨b,hb,hb'⟩ := curve_parameter _ hx h
  have ha' : b 0 ∣ a := by
    rw [← Ideal.mem_span_singleton,← hb']
    exact mem_nonunits_iff.mpr ha
  apply dvd_trans _ (map_dvd (p.mapOs y) ha')
  have nonunit : ¬ IsUnit (p.mapOs y (b 0)) := by
    rw [isUnit_map_iff,← Ideal.span_singleton_eq_top,← hb']
    exact (maximalIdeal.isMaximal _).ne_top
  have hu : IsUnit (diffVolume w y z 0 (z 0)) := by
    rw [diffVolume,Function.update_eq_self]
    exact w.volume_chart hz
  have hd := derivative_dvd (nat_unit q y) (diff_rule w y z 0)
    ((irreducible_iff_uniformizer _).mpr he) hu _ nonunit
  have eq : Function.update z 0 (p.mapOs y (b 0)) = p.mapOs y ∘ b := by
    funext i
    fin_cases i
    simp
  rw [diffVolume,eq,h.volume_pull w hp] at hd
  exact dvd_trans (dvd_mul_right _ _) hd

end DML.Ramification
