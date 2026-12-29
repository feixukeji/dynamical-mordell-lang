module

public import LineParam
public import ProjectiveLineDegree

/-! Factor the restriction through the target line and compute its degree. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open DML.Ramification
open OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false in
private theorem closed_factor_ker {Y Z W : Scheme.{0}} (j : Z ⟶ W)
    [IsClosedImmersion j] (g : Y ⟶ W) [AlgebraicGeometry.IsReduced Y] [QuasiCompact g]
    (h : Set.range g ⊆ Set.range j) : j.ker ≤ g.ker := by
  have hg : g.ker.radical = g.ker := by
    ext U : 2
    rw [radical_ideal, Scheme.Hom.ker_apply]
    apply le_antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hx
      have he : ((g.app U).hom x)^n = 0 := by
        rw [← map_pow]
        exact RingHom.mem_ker.mp hn
      exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n,he⟩)
    · exact Ideal.le_radical
  calc
    j.ker ≤ j.ker.radical := le_radical _
    _ = vanishingIdeal j.ker.support := vanishingIdeal_support.symm
    _ ≤ vanishingIdeal g.ker.support := by
      apply vanishingIdeal_antimono
      change (↑(g.ker.support) : Set W) ⊆ ↑(j.ker.support)
      rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
        j.isClosedMap.isClosed_range.closure_eq]
      exact j.isClosedMap.isClosed_range.closure_subset_iff.mpr h
    _ = g.ker := vanishingIdeal_support.trans hg

set_option backward.isDefEq.respectTransparency false in
private theorem finite_line_dominant {K : Type} [Field K]
    {L : Scheme.{0}} [AlgebraicGeometry.IsIntegral L]
    (π : L ⟶ Sp K) [LocallyOfFiniteType π] (u : L ⟶ L) [IsFinite u] :
    IsDominant u := by
  let η := genericPoint L
  have he : u η = η := by
    by_contra hn
    have hl : u η < η := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes _, fun h => hn
        ((show u η ⤳ η from h).antisymm (genericPoint_specializes _)).eq⟩
    have hh := height_strictMono hl (π.height_lt_top _)
    rw [height_image π u] at hh
    exact lt_irrefl _ hh
  constructor
  intro x
  exact (genericPoint_specializes x).mem_closed isClosed_closure (subset_closure ⟨η,he⟩)

set_option backward.isDefEq.respectTransparency false in
theorem line_restriction_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [AlgebraicGeometry.IsIntegral (Sp K ⨯ PSpace (Fin 2))]
    (f : space K ⟶ space K) [IsFinite f] {d : ℕ}
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (i j : Sp K ⨯ PSpace (Fin 2) ⟶ space K)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hiK : i ≫ base K = prod.fst) (hjK : j ≫ base K = prod.fst)
    (hi : (i.lineMap (hyperplane K)).Isomorphic (PSpace.relO1 (Sp K) (Fin 2)))
    (hj : (j.lineMap (hyperplane K)).Isomorphic (PSpace.relO1 (Sp K) (Fin 2)))
    (hr : Set.range (i ≫ f) ⊆ Set.range j) :
    ∃ u : Sp K ⨯ PSpace (Fin 2) ⟶ Sp K ⨯ PSpace (Fin 2),
      IsFinite u ∧ ∃ _ : IsDominant u, u ≫ j = i ≫ f ∧ coverDegree u = d := by
  let g := i ≫ f
  have : IsFinite g := by dsimp [g]; infer_instance
  have hk := closed_factor_ker j g hr
  let u := IsClosedImmersion.lift j g hk
  have hu : u ≫ j = i ≫ f := IsClosedImmersion.lift_fac j g hk
  have : IsFinite (u ≫ j) := by rw [hu]; infer_instance
  have : IsFinite u := IsFinite.of_comp u j
  let π : Sp K ⨯ PSpace (Fin 2) ⟶ Sp K := prod.fst
  have : LocallyOfFiniteType π := inferInstance
  have : IsDominant u := finite_line_dominant π u
  have huK : u ≫ π = π := by
    dsimp [π]
    rw [← hjK, ← Category.assoc, hu, Category.assoc, hf, hiK, hjK]
  have : Smooth π := inferInstance
  have : Flat u := u.flat_of_smooth_lqf π π (fun x => by
    change (prod.fst : Sp K ⨯ PSpace (Fin 2) ⟶ Sp K).rdim (u x) ≤
      (prod.fst : Sp K ⨯ PSpace (Fin 2) ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective π := inferInstance
  have hdim : topologicalKrullDim ↥(Sp K ⨯ PSpace (Fin 2)) = 1 := by
    rw [PSpace.dim]; simp
  let L := PSpace.relO1 (Sp K) (Fin 2)
  have hpol : (u.lineMap (j.lineMap (hyperplane K))).Isomorphic
      ((i.lineMap (hyperplane K))^d) := by
    have hh := hp.pull i
    rw [map_pow, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      ← hu, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] at hh
    exact hh
  have hL : (u.lineMap L).Isomorphic (L^d) := by
    have hh := (hj.pull u).symm.trans (hpol.trans (by
      exact hi.pow d))
    exact hh
  have hdeg := flat_projection π hdim π hdim u huK L
  have hdeg' := degree_congr π hdim hL
  rw [DML.Numeric.power_degree π hdim] at hdeg'
  have h1 : degree L = 1 := degree_relO1_line K
  rw [h1, mul_one] at hdeg'
  rw [h1, mul_one] at hdeg
  exact ⟨u,inferInstance,inferInstance,hu,by exact_mod_cast hdeg.symm.trans hdeg'⟩

end DML.ProjectivePlane
