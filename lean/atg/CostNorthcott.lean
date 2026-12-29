import TwoHeightComparison

noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (g : Geometric K K L) {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {H : X.Line} {n : ℕ}
    {s : Fin n → X.Raw} (hs : H.Generates s) (C : ℝ)

include hs

theorem bounded_cost_coordinate {m : ℕ} {p r : X.Raw} (hm : (H^m).Reg p)
    (hr : X.RegOn (X.unitOpen p) r) :
    ∃ S : Set K, S.Finite ∧ ∀ x : X.pt K, x.hom ≫ π = 𝟙 _ →
      x.support ∈ X.unitOpen p →
      (∀ᶠ i in g.large, g.cost s x i ≤ C * g.w i) → x.eval r ∈ S := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨a,_,v,hv,he,_⟩ := ((eventually_gt_atTop 0).and (hm.eventually_extend_func hr)).exists
  let t : Fin 2 → X.Raw := ![p^a,v]
  have ht (j : Fin 2) : (H^(m*a)).Reg (t j) := by
    rw [pow_mul]
    fin_cases j
    · exact hm.pow a
    · exact hv
  obtain ⟨D,hD,hb⟩ := g.section_bound π (hs.pow (m*a)) ht
  refine ⟨{v : K | ∀ᶠ i in g.large, height (g.e i (algebraMap K K v)) ≤
    ((m*a:ℕ)*C+D)*g.w i},g.northcott _,?_⟩
  intro x hx hU hC
  have hx' : x.hom ≫ π = Sp.map (algebraMap K K) := by
    rw [hx,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
  have hh : g.Projective (fun j => x.eval (t j)) ((m*a:ℕ)*C+D) := by
    filter_upwards [hb x hx',g.cost_pow s x (m*a),hC] with i hi hp hC'
    rw [hp] at hi
    unfold cost at hi hC'
    change projectiveHeight (fun j => g.e i (x.eval (t j))) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hC' (Nat.cast_nonneg (m*a) : (0:ℝ) ≤ _)]
  have h0 : x.eval (t 0) ≠ 0 := by
    change x.eval (p^a) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ ((hm.mem_unitOpen.mp hU).map x.evalOs).ne_zero
  have hrat := hh.ratio (j := 0) h0 1
  have e : x.eval (t 1) = x.eval (t 0) * x.eval r := by
    rw [← map_mul]
    exact x.eval_congr (he _ hU)
  unfold Small at hrat
  rw [e,mul_comm (x.eval (t 0)),mul_left_comm,inv_mul_cancel₀ h0,mul_one] at hrat
  simpa only [mem_ofPred_eq,show algebraMap K K = RingHom.id K from rfl,RingHom.id_apply] using hrat

theorem finite_bounded_cost_points (ha : H.IsAmple) :
    {x : X.pt K | x.hom ≫ π = 𝟙 _ ∧
      ∀ᶠ i in g.large, g.cost s x i ≤ C*g.w i}.Finite := by
  obtain ⟨m,_,J,_,p,hm,haff⟩ := ha.exists_generates
  let U (j : J) := {x : X.pt K | x.hom ≫ π = 𝟙 _ ∧ x.support ∈ X.unitOpen (p j) ∧
    ∀ᶠ i in g.large, g.cost s x i ≤ C*g.w i}
  have hu (j : J) : (U j).Finite := by
    obtain ⟨c,he⟩ := AChart.exists_chart π (haff j)
    have hr (i : c.I) : X.RegOn (X.unitOpen (p j)) (c.z i) := he ▸ c.reg i
    choose S hS hB using fun i => bounded_cost_coordinate g π hs C (hm.reg j) (hr i)
    refine Set.Finite.of_finite_image (f := fun x : X.pt K => c.ev x)
      ((Set.Finite.pi' hS).subset ?_) ?_
    · rintro _ ⟨x,⟨hx,hp',hc⟩,rfl⟩
      exact fun i => hB i x hx hp' hc
    · rintro x ⟨hx,hx',_⟩ y ⟨hy,hy',_⟩ e
      exact c.pt_ext (by rwa [he]) (by rwa [he]) (Scheme.pt.ext (hx.trans hy.symm)) e
  refine (Set.finite_iUnion hu).subset ?_
  rintro x ⟨hx,hc⟩
  obtain ⟨j,hj⟩ := hm.exists_isUnit x.support
  exact mem_iUnion.mpr ⟨j,hx,(hm.reg j).mem_unitOpen.mpr hj,hc⟩

end DML.Specialization.Geometric
