import DescendLinearFailure
import LinearSectionChange
import ExcessChange
import LinePointLength

/-! Descend a scheme DML failure to a smaller algebraically closed
field of finite transcendence degree with the specified line, then
lift the resulting exceptional point back to the original plane. -/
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

omit [IsAlgClosed K] [CharZero K] in
theorem line_coefficients_up {F : Type} [Field F] (e : Sp K ⟶ Sp F)
    (a : Triple K) (b : Triple F) (hab : ∀ i, Sp.pre e (b i) = a i)
    (m : Line F) (hm : ∀ z, ¬ IsUnit (linearSection b z) ↔ z ∈ m.carrier)
    (ha : zeroSet (linForm a) = l.carrier) :
    (⇑(dropPlane e)) ⁻¹' m.carrier = l.carrier := by
  ext z
  rw [mem_preimage,← hm,← (dropPlane e).isUnit_rawMap,linear_section_change,
    show (fun i => Sp.pre e (b i)) = a from funext hab,← ha]
  change _ ↔ ¬ IsUnit (PSpace.poly (linForm a) z)
  rw [poly_linForm]

include hf hd hp hl

theorem line_scheme_obstruction (bad : ¬ SchemeDML f) :
    PeriodicExcess f l d ∧ (l.carrier ∩ exceptionalPoints f).Nonempty := by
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
  refine ⟨(excess_change b v f hm hv hf hd hp' m l hpre).mpr (LineChain.excess m hn chain),?_⟩
  have := iterate_dominant v n
  have : IsFinite (morphismIterate v n) := by
    suffices ∀ k, IsFinite (morphismIterate v k) from this n
    intro k
    induction k with
    | zero => rw [morphismIterate]; infer_instance
    | succ k ih => rw [morphismIterate]; infer_instance
  obtain ⟨x,hx,hcl,hfix,hs⟩ := LineChain.exceptional (iterate_over v _ hv n)
    (one_lt_pow₀ hd hn.ne') (polarized_iterate v hp' n) m
    (line_invariant_iterate m v hmi n) chain
  have hexc : x ∈ exceptionalPoints v := by
    refine ⟨hcl,n,hn,(iterate_apply v n x).symm.trans hfix,?_⟩
    exact fun z hz => hs.le ((iterate_apply v n z).trans hz)
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (plane_square b) x
    (Classical.ofNonempty : Sp K) (Subsingleton.elim ..)
  change dropPlane b z = x at hz
  refine ⟨z,hpre.le (show dropPlane b z ∈ m.carrier from hz.symm ▸ hx),?_⟩
  exact exceptional_up (base _) (base K) _ b (plane_square b) v f hm (by rwa [hz])

end DML.ProjectivePlane
