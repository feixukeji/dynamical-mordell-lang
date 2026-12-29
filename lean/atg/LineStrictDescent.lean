import ReturnTransport

/-! Descend with the given line, then keep the same exceptional centre
through the ascent of every strict return. -/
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
open DML.Extension

include hf hd hp hl

theorem line_scheme_strict (bad : ¬ SchemeDML f) :
    ∃ p ∈ l.carrier, p ∈ maximalCycles f d ∧ StrictReturns f p d := by
  obtain ⟨G⟩ := exists_planeForms f hp
  obtain ⟨a,_,ha,_,_,hL⟩ := line_power_form hf hd hp l hl G
  obtain ⟨L,hLfg,haL,g,hg,he,hbad⟩ := descend_linear_failure f hf bad a
  let e := Sp.map (algebraMap L K)
  obtain ⟨v,hv,hev,down⟩ := plane_change_map (geomBase L) g hg
  have hb : ¬ SchemeDML v := fun h => hbad (scheme_down (base L) g hg _ (down h))
  obtain ⟨b,hb'⟩ := lift_plane_field e
  have hm := change_middle b (geomBase L) hv hf hev (by rw [hb']; exact he)
  let A : Triple (AlgebraicClosure L) := fun i => algebraMap L _ (⟨a i,haL i⟩ : L)
  have hA (i) : Sp.pre b (A i) = a i := by
    have eq : (Sp.pre b).comp (algebraMap L (AlgebraicClosure L)) = algebraMap L K := by
      have h : Sp.map ((Sp.pre b).comp (algebraMap L (AlgebraicClosure L))) = e := by
        rw [Sp.map_comp,Sp.map_pre]
        exact hb'
      simpa only [e,Sp.pre_map] using congrArg Sp.pre h
    exact DFunLike.congr_fun eq (⟨a i,haL i⟩ : L)
  have hAn : A ≠ 0 := by
    intro hh
    apply ha
    funext i
    rw [← hA,hh,Pi.zero_apply,map_zero,Pi.zero_apply]
  obtain ⟨m,hml⟩ := Line.of_combination A hAn
  have hpre := line_coefficients_up l b a A hA m hml hL
  obtain ⟨_,_,r,hr,hp'⟩ := failure_expands v hv
    (fun h => hb (FieldDML.to_scheme _ _ _ h))
  have hd' := unique_degree f hp (change_weight v hp' b f hm)
  subst r
  have hmi := (line_invariant_change b v f hm m l hpre).mp hl
  obtain ⟨E,hE,hAlg⟩ := fg_subfield (F := AlgebraicClosure L)
    (IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hLfg))
  obtain ⟨n,hn,chain⟩ := line_chain_failure hv hd hp' m hmi E hE hb
  obtain ⟨x,hx,hmx,hst⟩ := chain.strict_returns hv hd hp' m hmi hn
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (plane_square b) x
    (Classical.ofNonempty : Sp K) (Subsingleton.elim ..)
  change dropPlane b z = x at hz
  refine ⟨z,hpre.le (show dropPlane b z ∈ m.carrier from hz.symm ▸ hx),?_,?_⟩
  · exact maximal_up (base _) (base K) _ b (plane_square b) v f hm (by rwa [hz])
  · exact (strict_returns_change b v f hm (z := z) (by rw [hz]; exact hmx.1) d).mpr
      (by rwa [hz])

end DML.ProjectivePlane
