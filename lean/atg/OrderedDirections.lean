module

public import PairDegree
public import PencilBase

/-! Corollary on the line in §7, with a quantitative conclusion on
every smooth projective curve mapping to the ordered-pair locus. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function


def PairBound (b : source K ⟶ source K) (l : ℕ) : Prop :=
  ∀ {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (q : D ⟶ Sp K) [IsProjective q],
    SmoothN q 1 → ∀ (u : Fin 2 → (D ⟶ source K)) [∀ i, IsDominant (u i)],
    (∀ i, u i ≫ lineBase K = q) →
    Function.Injective (fun i => u i ≫ morphismIterate b l) →
    ∀ G : D ⟶ source K, (∀ i, u i ≫ morphismIterate b (l+1) = G) →
    2 * degree ((u 0).lineMap (lineBundle K)) ≤ degree (canonical q)

theorem nonpcf_pair_bound (b : source K ⟶ source K) [IsDominant b]
    (hb : b ≫ lineBase K = lineBase K) {d : ℕ} (hd : 1 < d)
    (hp : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))
    (h : ¬ LinePCF b) : ∀ᶠ l in atTop, PairBound b l := by
  have := Line.integral_source K
  obtain ⟨x,hx,hr,hi⟩ := exists_wandering_critical b hb h
  obtain ⟨n,hn⟩ := (direction_late b hb x hi).exists
  filter_upwards [eventually_ge_atTop (3+n)] with l hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show n ≤ l by omega)
  intro D _ q _ w u _ hu hsep G he
  exact pair_degree_bound (Line.source_smooth K) w b hb hn k u hu hsep G he hx hr
    (degree_relO1_line K) hd hp (by omega)

theorem direction_ample (K : Type) [Field K] : (lineBundle K).IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  exact (PSpace.isVeryAmple_relO1 (Fin 2) (Sp K)).isAmple

omit [CharZero K] in
theorem PairBound.positive {b : source K ⟶ source K} {l : ℕ} (h : PairBound b l)
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (q : D ⟶ Sp K) [IsProjective q]
    (w : SmoothN q 1) (u : Fin 2 → (D ⟶ source K)) [∀ i, IsDominant (u i)]
    [IsFinite (u 0)] (hu : ∀ i, u i ≫ lineBase K = q)
    (hi : Function.Injective (fun i => u i ≫ morphismIterate b l))
    (G : D ⟶ source K) (he : ∀ i, u i ≫ morphismIterate b (l+1) = G) :
    0 < degree (canonical q) := by
  have hp := ample_degree_pos w ((direction_ample K).pull_affine (u 0))
  have hdeg := h q w u hu hi G he
  omega

end DML.ProjectivePlane
