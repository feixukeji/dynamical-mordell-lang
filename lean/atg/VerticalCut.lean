import VerticalWeight
import LineJets
import TransversalLine

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order
open DML.ProjectivePlane IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

private theorem range_curve_eq_closure {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (j : Y ⟶ X) [IsClosedImmersion j] (hy : topologicalKrullDim Y = 1)
    {x : X} (hx : Order.height x = 1) (hxr : x ∈ range j) :
    range j = closure {x} := by
  classical
  obtain ⟨z,hz⟩ := hxr
  have hn : ¬ IsClosed {z} := by
    intro hc
    have hc' : IsClosed {x} := by rw [← hz]; simpa using j.isClosedMap _ hc
    rw [height_zero_of_closed hc'] at hx
    exact zero_ne_one hx
  have hg : z = genericPoint Y := by
    by_contra hne
    have hlt : z < genericPoint Y := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes _,fun h => hne
        ((show z ⤳ genericPoint Y from h).antisymm (genericPoint_specializes z)).eq⟩
    have he := Scheme.dim_eq_height (x := genericPoint Y) (fun w => genericPoint_specializes w)
    rw [hy] at he
    have htop : Order.height (genericPoint Y) = 1 := WithBot.coe_eq_coe.mp he.symm
    have hle : Order.height z ≤ Order.height (genericPoint Y) :=
      Order.height_mono (show z ≤ genericPoint Y from genericPoint_specializes z)
    have hz0 : Order.height z = 0 := by
      have hh := Order.height_strictMono hlt (hle.trans_lt (by rw [htop]; simp))
      rw [htop] at hh
      exact Order.lt_one_iff.mp hh
    have hc : IsClosed {z} := by
      apply isClosed_of_closure_subset
      intro w hw
      have hwz : w ≤ z := specializes_iff_mem_closure.mpr hw
      apply mem_singleton_iff.mpr
      by_contra hnz
      have hwlt : w < z := lt_iff_le_not_ge.mpr ⟨hwz,fun h =>
        hnz ((show w ⤳ z from h).antisymm hwz).eq⟩
      have hh := Order.height_strictMono hwlt
        ((Order.height_mono hwz).trans_lt (by rw [hz0]; simp))
      rw [hz0] at hh
      exact (not_lt_of_ge bot_le) hh
    exact hn hc
  have hh := (genericPoint_spec Y).image j.continuous
  rw [image_univ, j.isClosedMap.isClosed_range.closure_eq, ← hg, hz] at hh
  exact hh.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem vertical_cut_of_pullback {k : Type} [Field k] {X Y V B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral B]
    (_π : X ⟶ Sp k) (p : X ⟶ B) [IsDominant p]
    (i : V ⟶ B) [IsClosedImmersion i] (j : Y ⟶ X) (q : Y ⟶ V)
    (sq : IsPullback j q p i) {L : B.Line} {s : B.Raw} (hc : Cut i L s)
    (hy : topologicalKrullDim Y = 1) {x : X} (hx : Order.height x = 1)
    (hxr : x ∈ range j) : Cut (incl x) (p.lineMap L) (p.rawMap s) := by
  classical
  have : IsClosedImmersion j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsClosedImmersion i)
  have hr := range_curve_eq_closure j hy hx hxr
  have := (incl x).isEmbedding
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have sq' : IsPullback u j (incl x) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hker : j.ker = (incl x).ker := by
    simpa using Scheme.IdealSheafData.ker_of_closed_pullback sq'.flip
  have hr0 : s ≠ 0 := fun h =>
    (hc.regular (i (Classical.choice (show Nonempty V from by
      obtain ⟨z,_,_⟩ := hxr
      exact ⟨q z⟩)))).ne_zero (congrFun h _)
  have hp0 : p.rawMap s ≠ 0 := by
    intro he0
    have hh := congrArg X.atGen he0
    rw [p.atGen_rawMap, map_zero] at hh
    exact (gen_unit_of_ne hc.toCuts.reg hr0).ne_zero
      ((map_eq_zero_iff _ p.mapFn.injective).mp hh)
  have hreg : (p.lineMap L).Reg (p.rawMap s) := hc.toCuts.reg.pull p
  refine ⟨?_,fun z => IsRegular.of_ne_zero ((reg_ne_zero_iff hreg z).mp hp0)⟩
  rw [← hker, Scheme.IdealSheafData.ker_of_closed_pullback sq]
  exact hc.toCuts.comap p

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem line_point_cut {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l : DML.ProjectivePlane.Line K) (y : DML.ProjectivePlane.source K)
    (hy : IsClosed {y}) :
    ∃ s : (DML.ProjectivePlane.source K).Raw,
      Cut (incl y) (l.incl.lineMap (DML.ProjectivePlane.hyperplane K)) s := by
  classical
  have := Line.integral_source K
  have := l.closed_immersion
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have hp : IsClosed {l.incl y} := by simpa using l.incl.isClosedMap _ hy
  obtain ⟨q,hq,hqc⟩ := nonempty_inter_closedPoints
    (show (l.carrierᶜ : Set (space K)).Nonempty from Set.nonempty_compl.mpr l.proper)
    l.closed.isOpen_compl.isLocallyClosed
  have hpq : l.incl y ≠ q := fun e => hq (e ▸ mem_range_self y)
  obtain ⟨m,hm,hmq⟩ := Line.through hp hqc hpq
  have hne : l.carrier ≠ m.carrier := fun e => hq (e.symm ▸ hmq)
  obtain ⟨t,ht,het⟩ := m.equation
  let s := l.incl.rawMap t
  have hs : (l.incl.lineMap (hyperplane K)).Reg s := ht.pull l.incl
  have hzero (z : source K) : ¬ IsUnit (s z) ↔ z = y := by
    change (¬ IsUnit (l.incl.rawMap t z)) ↔ z = y
    rw [l.incl.isUnit_rawMap, het]
    constructor
    · intro hz
      apply l.incl.isEmbedding.injective
      by_contra hn
      exact hne (Line.pair_unique l m hp (Ne.symm hn) (mem_range_self y)
        (mem_range_self z) hm hz)
    · intro e
      rwa [e]
  have hn : s y ∉ maximalIdeal ((source K).Os y)^2 :=
    line_section_not_square l m hne hp (mem_range_self _) hm rfl ht het
  have hmy : s y ∈ maximalIdeal ((source K).Os y) := mem_nonunits_iff.mpr ((hzero y).mpr rfl)
  have := (Line.source_smooth K).smooth
  have := (lineBase K).isRegularLocalRing y
  have := (lineBase K).isDomain_os y
  have hdim := (lineBase K).rdim_eq y
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hy, zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os y) (Nat.cast_injective (R := ℕ∞) hdim.symm)
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible ((source K).Os y)
  have hm' := ha.maximalIdeal_eq
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show s y ∈ Ideal.span {a} from hm' ▸ hmy)
  have hbu : IsUnit b := by
    by_contra h
    apply hn
    rw [hb, pow_two]
    exact Ideal.mul_mem_mul (show a ∈ maximalIdeal _ from hm'.symm ▸ Ideal.subset_span (mem_singleton _))
      (mem_nonunits_iff.mpr h)
  have hspan : Ideal.span {s y} = maximalIdeal ((source K).Os y) := by
    rw [hb, Ideal.span_singleton_mul_right_unit hbu, ← hm']
  refine ⟨s,⟨hs,?_⟩,?_⟩
  · intro z
    by_cases hz : z = y
    · subst z
      rw [stalk_at_prime, hspan]
    · have hu : IsUnit (s z) := not_not.mp (mt (hzero z).mp hz)
      have hk : (incl y).ker.stalk z = ⊤ := by
        by_contra hh
        have hz' := (mem_support_iff_stalk_ne_top _).mpr hh
        rw [(incl y).mem_support_ker, locus_range, hy.closure_eq] at hz'
        exact hz (mem_singleton_iff.mp hz')
      rw [hk, Ideal.span_singleton_eq_top.mpr hu]
  · intro z
    apply IsRegular.of_ne_zero
    have hs0 : s ≠ 0 := fun e => hn (by rw [e]; exact (maximalIdeal _ ^ 2).zero_mem)
    exact (reg_ne_zero_iff hs z).mp hs0

end DML.Ramification
