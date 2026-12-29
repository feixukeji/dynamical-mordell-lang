import FullChart
import FieldIterate

/-! The chart test need only hold on a single positive iterate
at a single periodic point, including after algebraic closure. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Graph DML.Extension DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral

variable {K : Type} [Field K] [CharZero K]
    {f : space K ⟶ space K} (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hd hp

theorem chart_return_field [IsAlgClosed K] [IsFinite f] [IsDominant f]
    (hn : ¬ InvariantCurve f) {n : ℕ} (h : 0 < n)
    {p : space K} {u : Axes K} (hc : u.Centered p)
    (hcl : IsClosed {p}) (hfix : morphismIterate f n p = p)
    (ht : letI := iterate_dominant f n
          FiniteChartTest (morphismIterate f n) u (d^n)) :
    FieldDML (base K) f hf := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  exact FieldDML.of_iterate _ _ _ h
    (finite_test_field (iterate_over f _ hf n) (one_lt_pow₀ hd h.ne') (polarized_iterate f hp n)
      (fun hi => hn (invariantCurve_of_iterate f n h hi)) hc hcl hfix ht)

theorem geometric_chart_return_field
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K)) [IsDominant g]
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (hn : ¬ InvariantCurve g) {n : ℕ} (h : 0 < n)
    {p : space (AlgebraicClosure K)} {u : Axes (AlgebraicClosure K)} (hc : u.Centered p)
    (hcl : IsClosed {p}) (hfix : morphismIterate g n p = p)
    (ht : letI := iterate_dominant g n
          FiniteChartTest (morphismIterate g n) u (d^n)) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have hdim := rank_two (base (AlgebraicClosure K)) (surface (AlgebraicClosure K))
  have : Flat g := g.flat_of_smooth_lqf (base _) (base _) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate g n).1
  have := iterate_dominant g n
  have hn' : ¬ InvariantCurve (morphismIterate g n) :=
    fun hi => hn (invariantCurve_of_iterate g n h hi)
  have hg' := iterate_over g _ hg n
  have hd' := one_lt_pow₀ hd h.ne'
  have hp' := polarized_iterate g (change_weight f hp _ g he) n
  have hv := (eigen_iff_finite_test hg' hd' hp' hc hcl hfix).mpr ht
  obtain ⟨q,hq,hpen⟩ := eigen_pencil hg' hd' hp' hn' hc hfix hv
  exact bad (FieldDML.of_iterate _ _ _ h (geometric_pencil_field _ (iterate_over f _ hf n)
    hd' (polarized_iterate f hp n) _ hg' (iterate_compatible _ he n)
    hq hpen (no_lines_of_no_curve _ hn')))

theorem chart_return_uniform [IsFinite f] [IsDominant f]
    {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra.IsAlgebraic K F] [IsAlgClosed F]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    (g : space F ⟶ space F) [IsDominant g] (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane (Sp.map (algebraMap K F)) = dropPlane (Sp.map (algebraMap K F)) ≫ f)
    (hn : ¬ InvariantCurve g) {n : ℕ} (h : 0 < n)
    {p : space F} {u : Axes F} (hc : u.Centered p)
    (hcl : IsClosed {p}) (hfix : morphismIterate g n p = p)
    (ht : letI := iterate_dominant g n
          FiniteChartTest (morphismIterate g n) u (d^n))
    {x : space F} (hx : x ∈ primes g) (hi : Function.Injective (fun k : ℕ => (⇑g)^[k] x)) :
    ∀ Y : Set (space K), IsClosed Y → Uniform f (rational (base K)) Y := by
  apply plane_uniform_of_no_chain fg (algebraic_trdeg K F).symm (algebraMap K F)
    f hf hd hp g hg he
  intro chain
  have gp := change_weight f hp _ g he
  obtain ⟨_,_,_⟩ := wandering_map_data (base F) (surface F) g hg (ample F) hd gp hi
  have := (finite_flat_iterate g n).1
  have := iterate_dominant g n
  have hn' : ¬ InvariantCurve (morphismIterate g n) :=
    fun hh => hn (invariantCurve_of_iterate g n h hh)
  have hg' := iterate_over g _ hg n
  have hd' := one_lt_pow₀ hd h.ne'
  have hp' := polarized_iterate g gp n
  have hv := (eigen_iff_finite_test hg' hd' hp' hc hcl hfix).mpr ht
  have hcrit : x ∈ primes (morphismIterate g n) :=
    ⟨hx.1,critical_iterate (rank_two (base F) (surface F)) hg hx.2 h⟩
  have inj : Function.Injective (fun k : ℕ => (⇑(morphismIterate g n))^[k] x) := by
    have e (k : ℕ) : (⇑(morphismIterate g n))^[k] x = (⇑g)^[n*k] x := by
      rw [← iterate_apply,iterate_mul_hom,iterate_apply]
    exact fun i j hh => Nat.eq_of_mul_eq_mul_left h (hi ((e i).symm.trans (hh.trans (e j))))
  exact eigen_exclusion hg' hd' hp' hn' hc hfix hv hcrit inj ((show GrowingChain g from chain).iterate n h)

end DML.ProjectivePlane
