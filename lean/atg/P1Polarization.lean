import P1VerticalCut
import DivisorFrame
import NumericFinitePull

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard

theorem cut_exists_iso {X Y : Scheme.{0}} (j : Y ⟶ X) {L M : X.Line}
    (h : L.Isomorphic M) {s : X.Raw} (hs : Cut j L s) :
    ∃ t : X.Raw, Cut j M t := by
  classical
  obtain ⟨u,hu⟩ := h
  refine ⟨(show X.Raw from u.val)*s,?_,?_⟩
  · constructor
    · rw [← hu, reg_principal_mul]
      exact hs.toCuts.reg
    · intro x
      rw [hs.toCuts.stalk x, Pi.mul_apply, mul_comm (u.val x),
        Ideal.span_singleton_mul_right_unit (u.isUnit.apply x)]
      rfl
  · intro x
    exact ((u.isUnit.apply x).isRegular).mul (hs.regular x)

private theorem unit_frame_iso {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {L M : X.Line} {a : X.Fn} (ha : a ≠ 0)
    (h : ∀ x : X, LocalUnit x ((M/L).coeff x * a)) : L.Isomorphic M := by
  have hs : (M/L).Reg ((M/L).extendFn a) :=
    fun x => ((localUnit_iff ha).mp (h x)).1.regAt_extendFn
  have hu : IsUnit ((M/L).extendFn a) := by
    apply Pi.isUnit_iff.mpr
    intro x
    obtain ⟨u,hu⟩ := h x
    have he : (M/L).extendFn a x = u.val := X.toFn_injective x
      (((localUnit_iff ha).mp (h x)).1.toFn_extendFn.trans hu.symm)
    rw [he]
    exact u.isUnit
  exact ⟨hu.unit,principal_mul_eq_iff.mpr hs⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem curve_cyclic {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp k)
    [IsProjective π] (h : SmoothN π 1) (A : X.Line)
    (cuts : ∀ x : X, IsClosed {x} → ∃ s : X.Raw, Cut (incl x) A s) :
    ∀ L : X.Line, ∃ n : ℤ, (A^n).Isomorphic L := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have hd : topologicalKrullDim X = 1 := dim_curve h
  have localCut (x : X) (hx : IsClosed {x}) :
      ∃ s : X.Raw, Cut (incl x) A s ∧
        Irreducible (s x) := by
    obtain ⟨s,hs⟩ := cuts x hx
    have := h.smooth
    have := π.isRegularLocalRing x
    have := π.isDomain_os x
    have he := π.rdim_eq x
    rw [h.rdim, height_zero_of_closed hx, zero_add, Scheme.coheight_of_regular] at he
    have := dvr_of_embedding_dim (X.Os x) (Nat.cast_injective (R := ℕ∞) he.symm)
    refine ⟨s,hs,IsDiscreteValuationRing.irreducible_iff_uniformizer _ |>.mpr ?_⟩
    rw [← hs.toCuts.stalk, stalk_at_prime]
  intro L
  let a : X.Fn := 1
  let U : Set X := {x | L.Regular x a ∧ (L⁻¹).Regular x a⁻¹}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hx =>
    hx.1.eventually.and hx.2.eventually
  have hgen : genericPoint X ∈ U :=
    ⟨regular_genericPoint L a, regular_genericPoint L⁻¹ a⁻¹⟩
  have hfin := (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve hd
    hU.isClosed_compl (show Uᶜ ≠ univ from fun he => (he.ge (mem_univ _)) hgen))
  have ha : a ≠ 0 := one_ne_zero
  have hgood (x : X) (hx : x ∉ Uᶜ) : LocalUnit x (L.coeff x * a) :=
    (localUnit_iff ha).mpr (not_not.mp hx)
  have aux (T : Finset X) : (∀ x ∈ T, IsClosed {x}) →
      ∀ (M : X.Line) (b : X.Fn), b ≠ 0 →
      (∀ x, x ∉ T → LocalUnit x (M.coeff x * b)) →
      ∃ n : ℤ, (A^n).Isomorphic M := by
    induction T using Finset.induction_on with
    | empty =>
      intro _ M b hb hg
      refine ⟨0,?_⟩
      rw [zpow_zero]
      have hh := unit_frame_iso (L := 1) (M := M) hb (fun x => by
        simpa using hg x (by simp))
      exact hh
    | @insert x T hx ih =>
      intro hc M b hb hg
      obtain ⟨s,hs,hirr⟩ := localCut x (hc x (Finset.mem_insert_self ..))
      have hs0 : X.atGen s ≠ 0 := (gen_unit_of_ne hs.toCuts.reg
        (fun he => (hs.regular x).ne_zero (congrFun he x))).ne_zero
      have := h.smooth
      have := π.isRegularLocalRing x
      have := π.isDomain_os x
      have he := π.rdim_eq x
      rw [h.rdim, height_zero_of_closed (hc x (Finset.mem_insert_self ..)), zero_add,
        Scheme.coheight_of_regular] at he
      have := dvr_of_embedding_dim (X.Os x) (Nat.cast_injective (R := ℕ∞) he.symm)
      have hc0 : M.coeff x * b ≠ 0 := mul_ne_zero (M.coeff_ne_zero x) hb
      obtain ⟨n,hn⟩ := local_strip hirr hc0
      let M' := M / A^n
      let b' := b / (X.atGen s)^n
      have hb' : b' ≠ 0 := div_ne_zero hb (zpow_ne_zero _ hs0)
      have hg' (y : X) (hy : y ∉ T) : LocalUnit y (M'.coeff y * b') := by
        have heq : M'.coeff y * b' = (M.coeff y * b) /
            ((A.coeff y * X.atGen s)^n) := by
          dsimp only [M', b']
          rw [coeff_div, coeff_zpow, mul_zpow]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ac_rfl
        rw [heq]
        by_cases hyx : y = x
        · subst y
          rw [← (hs.toCuts.reg x).toFn]
          exact hn
        · have hunit : IsUnit (s y) := hs.toCuts.isUnit_iff.mpr (by
            rw [(incl x).mem_support_ker, locus_range,
              (hc x (Finset.mem_insert_self ..)).closure_eq]
            exact hyx)
          have hu : LocalUnit y (A.coeff y * X.atGen s) := by
            rw [← (hs.toCuts.reg y).toFn]
            exact LocalUnit.of_unit hunit
          rw [div_eq_mul_inv]
          exact (hg y (by simp [hyx, hy])).mul (hu.zpow n).inv
      obtain ⟨m,hm⟩ := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
        M' b' hb' hg'
      have hh := hm.mul (LineBundle.Isomorphic.refl (A^n))
      rw [← zpow_add, show M' * A^n = M by simp [M']] at hh
      exact ⟨m+n,hh⟩
  obtain ⟨n,hn⟩ := aux hfin.1.toFinset (by
    intro x hx
    exact hfin.2 (hfin.1.mem_toFinset.mp hx)) L a ha (by
      intro x hx
      exact hgood x (fun hu => hx (hfin.1.mem_toFinset.mpr hu)))
  exact ⟨n,hn⟩

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem p1_polarized_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (b : source K ⟶ source K) [IsFinite b] [IsDominant b]
    (hb : b ≫ lineBase K = lineBase K) :
    (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ coverDegree b) := by
  classical
  have := integral K
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstance
  have : Smooth (lineBase K) := inferInstance
  have hs := Line.source_smooth K
  have : Flat b := b.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (b x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  let l := Classical.choose (exists_line_avoiding (genericPoint (space K)))
  have cuts (x : source K) (hx : IsClosed {x}) :
      ∃ s : (source K).Raw, Cut (incl x) (lineBundle K) s := by
    obtain ⟨s,hs⟩ := line_point_cut l x hx
    exact cut_exists_iso (incl x) l.pull hs
  obtain ⟨n,hn⟩ := curve_cyclic (lineBase K) hs (lineBundle K) cuts
    (b.lineMap (lineBundle K))
  have hdeg : degree (b.lineMap (lineBundle K)) = (coverDegree b : ℤ) := by
    rw [flat_projection (lineBase K) (Line.source_dim K) (lineBase K) (Line.source_dim K)
      b hb, lineBundle, degree_relO1_line, mul_one]
  have he := degree_congr (lineBase K) (Line.source_dim K) hn
  rw [DML.Numeric.curve_degree_zpow (lineBase K) (Line.source_dim K), lineBundle,
    degree_relO1_line, mul_one, hdeg] at he
  rw [he, zpow_natCast] at hn
  exact hn.symm

theorem p1_polarized_of_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (b : source K ⟶ source K) [IsFinite b] [IsDominant b]
    (hb : b ≫ lineBase K = lineBase K) {d : ℕ} (hd : coverDegree b = d) :
    (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d) := by
  rw [← hd]
  exact p1_polarized_degree b hb

end DML.ProjectivePlane
