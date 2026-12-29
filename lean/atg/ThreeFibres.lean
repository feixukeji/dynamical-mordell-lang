import CurveRamificationOrder
import LineImageDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing IsDiscreteValuationRing Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem curve_three_single_fibres {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] (π : C ⟶ Sp K)
    [IsProjective π] (h : SmoothN π 1) (u : C ⟶ C) [IsFinite u] [IsDominant u]
    (hu : u ≫ π = π) {d : ℕ} (hd : 1 < d) (hdeg : coverDegree u = d)
    {a b c : C}
    (ha : IsClosed {a}) (hb : IsClosed {b}) (hc : IsClosed {c})
    (ha' : IsClosed {u a}) (hb' : IsClosed {u b}) (hc' : IsClosed {u c})
    (hua : (⇑u) ⁻¹' {u a} = {a}) (hub : (⇑u) ⁻¹' {u b} = {b})
    (huc : (⇑u) ⁻¹' {u c} = {c}) : a = b ∨ a = c ∨ b = c := by
  classical
  have := h.smooth
  have : Flat u := u.flat_of_smooth_lqf π π (fun x => by rw [h.rdim, h.rdim])
  have hdim : topologicalKrullDim C = 1 := dim_curve h
  let J := h.jacobian h hu
  have hreg : (canonical π / u.lineMap (canonical π)).Reg J := h.reg_jacobian h hu
  have hn : J ≠ 0 := fun hh => jacobian_ne_zero h h u hu (genericPoint C) (congrFun hh _)
  have hdeg' : degree (canonical π / u.lineMap (canonical π)) ≤ (2:ℤ) * (d-1) := by
    rw [degree_div π hdim, flat_projection π hdim π hdim u hu, hdeg]
    have hh := canonical_floor h
    have hd' : (0:ℤ) ≤ (d:ℤ)-1 := by omega
    nlinarith
  have hzero : zeros J ≤ 2*(d-1) := by
    rw [degree_eq_zeros π hdim hreg hn] at hdeg'
    have he : (d:ℤ)-1 = (↑(d-1):ℤ) := by omega
    rw [he] at hdeg'
    exact_mod_cast hdeg'
  have hf := finiteZeros π hdim.le hreg hn
  have hpos (z : C) (hz : IsClosed {z}) (huz : IsClosed {u z})
      (hs : (⇑u) ⁻¹' {u z} = {z}) : d-1 ≤ (vanishing J z).toNat := by
    have hl := singleton_length π u z huz hs
    rw [hdeg] at hl
    have hj := jacobian_order_of_length h u hu z hz huz (by omega : 0 < d) hl
    have := π.isRegularLocalRing z
    have e := π.rdim_eq z
    rw [h.rdim, height_zero_of_closed hz, zero_add, Scheme.coheight_of_regular] at e
    have := dvr_of_embedding_dim (C.Os z) (by exact_mod_cast e.symm)
    have hv := (val_pow_mem (J z) (d-1)).mp hj
    let t := (addVal (C.Os z) (J z)).toNat
    have ht : addVal (C.Os z) (J z) = (t:ℕ∞) :=
      (ENat.natCast_toNat (mt addVal_eq_top_iff.mp (jacobian_ne_zero h h u hu z))).symm
    have he : vanishing J z = (t:ℕ∞) := by
      change Module.length (C.Os z) ((C.Os z) ⧸ Ideal.span {J z}) = _
      rw [span_of_val _ ht, length_quotient_pow_maximalIdeal]
    rw [ht] at hv
    rw [he, ENat.toNat_natCast]
    exact_mod_cast hv
  let F : C → ℕ := fun z => (vanishing J z).toNat
  have hF : Function.HasFiniteSupport F := by
    apply hf.finite.subset
    intro z hz
    change F z ≠ 0 at hz
    change vanishing J z ≠ 0
    intro he
    exact hz (by simp [F, he])
  by_contra! hne
  obtain ⟨hab,hac,hbc⟩ := hne
  have hd0 : 0 < d-1 := by omega
  have hsub : ({a,b,c} : Finset C) ⊆ hF.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    all_goals apply (Set.Finite.mem_toFinset hF).mpr
    · exact Nat.ne_of_gt (hd0.trans_le (hpos _ ha ha' hua))
    · exact Nat.ne_of_gt (hd0.trans_le (hpos _ hb hb' hub))
    · exact Nat.ne_of_gt (hd0.trans_le (hpos _ hc hc' huc))
  have hlow : 3*(d-1) ≤ ∑ z ∈ hF.toFinset, F z := calc
    3*(d-1) = ∑ _z ∈ ({a,b,c} : Finset C), (d-1) := by simp [hab,hac,hbc]
    _ ≤ ∑ z ∈ ({a,b,c} : Finset C), F z := by
      apply Finset.sum_le_sum
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hpos _ ha ha' hua
      · exact hpos _ hb hb' hub
      · exact hpos _ hc hc' huc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
  have he : zeros J = ∑ z ∈ hF.toFinset, F z := by
    change (∑ᶠ z, F z) = _
    exact finsum_eq_sum F hF
  omega

end DML.Ramification

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem line_three_fibres {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hr : f '' l.carrier ⊆ m.carrier)
    {a b c : space K} (ha : IsClosed {a}) (hb : IsClosed {b}) (hc : IsClosed {c})
    (hal : a ∈ l.carrier) (hbl : b ∈ l.carrier) (hcl : c ∈ l.carrier)
    (ha' : (⇑f) ⁻¹' {f a} = {a}) (hb' : (⇑f) ⁻¹' {f b} = {b})
    (hc' : (⇑f) ⁻¹' {f c} = {c}) : a = b ∨ a = c ∨ b = c := by
  classical
  have := Line.integral_source K
  have := l.closed_immersion
  have := m.closed_immersion
  have hrr : range (l.incl ≫ f) ⊆ range m.incl := by
    rintro _ ⟨z,rfl⟩
    exact hr ⟨_,mem_range_self _,rfl⟩
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl m.incl
    l.over m.over l.pull m.pull hrr
  have := hfin
  have := hdom
  obtain ⟨z,hz⟩ := hal
  obtain ⟨v,hv⟩ := hbl
  obtain ⟨w,hw⟩ := hcl
  have hbase : u ≫ lineBase K = lineBase K := by
    rw [← m.over, ← Category.assoc, hu, Category.assoc, hf, l.over, m.over]
  have single (z : source K) (p : space K) (hz : l.incl z = p)
      (hs : (⇑f) ⁻¹' {f p} = {p}) : (⇑u) ⁻¹' {u z} = {z} := by
    ext y
    constructor
    · intro hy
      apply mem_singleton_iff.mpr
      apply l.incl.isEmbedding.injective
      apply mem_singleton_iff.mp
      rw [hz]
      apply hs.le
      change f (l.incl y) = f p
      rw [← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hu,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, show u y = u z from hy]
    · intro hy
      rw [mem_singleton_iff.mp hy]
      rfl
  have overclosed (z : source K) (p : space K) (hz : l.incl z = p)
      (hc : IsClosed {p}) : IsClosed {z} :=
    IntegralFibers.reflects_closed l.incl z (hz ▸ hc)
  have hzcl := overclosed z a hz ha
  have hvcl := overclosed v b hv hb
  have hwcl := overclosed w c hw hc
  rcases curve_three_single_fibres (lineBase K) (Line.source_smooth K) u hbase hd hdeg
    hzcl hvcl hwcl (image_closed u hzcl) (image_closed u hvcl) (image_closed u hwcl)
    (single z a hz ha') (single v b hv hb') (single w c hw hc') with h | h | h
  · exact Or.inl (hz.symm.trans ((congrArg l.incl h).trans hv))
  · exact Or.inr (Or.inl (hz.symm.trans ((congrArg l.incl h).trans hw)))
  · exact Or.inr (Or.inr (hv.symm.trans ((congrArg l.incl h).trans hw)))

end DML.ProjectivePlane
