import FiniteCoefficients
import BoundaryObstructionChange

/-! Keep an entire finite family of specified lines and the original
degree while descending the failure to finite transcendence degree. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension

omit [IsAlgClosed K] [CharZero K] in
theorem drop_plane_surjective {L : Type} [Field L] (b : Sp K ⟶ Sp L) :
    Function.Surjective (dropPlane b) := by
  intro x
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (plane_square b) x
    (Classical.ofNonempty : Sp K) (Subsingleton.elim ..)
  exact ⟨z,hz⟩

omit [IsAlgClosed K] in
private theorem descend_one_line (L : IntermediateField ℚ K)
    (b : Sp K ⟶ Sp (AlgebraicClosure L))
    (hb : b ≫ geomBase L = Sp.map (algebraMap L K))
    (a : Triple K) (ha : a ≠ 0) (hL : zeroSet (linForm a) = l.carrier)
    (haL : ∀ i, a i ∈ L) :
    ∃ m : Line (AlgebraicClosure L), (⇑(dropPlane b)) ⁻¹' m.carrier = l.carrier := by
  let A : Triple (AlgebraicClosure L) := fun i => algebraMap L _ (⟨a i,haL i⟩ : L)
  have hA (i) : Sp.pre b (A i) = a i := by
    have eq : (Sp.pre b).comp (algebraMap L (AlgebraicClosure L)) = algebraMap L K := by
      have h : Sp.map ((Sp.pre b).comp (algebraMap L (AlgebraicClosure L))) =
          Sp.map (algebraMap L K) := by
        rw [Sp.map_comp,Sp.map_pre]
        exact hb
      simpa only [Sp.pre_map] using congrArg Sp.pre h
    exact DFunLike.congr_fun eq (⟨a i,haL i⟩ : L)
  have hAn : A ≠ 0 := by
    intro hh
    apply ha
    funext i
    rw [← hA,hh,Pi.zero_apply,map_zero,Pi.zero_apply]
  obtain ⟨m,hml⟩ := Line.of_combination A hAn
  exact ⟨m,line_coefficients_up l b a A hA m hml hL⟩

theorem descend_lines (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (bad : ¬ SchemeDML f) {I : Type} [Finite I] (lines : I → Line K) :
    ∃ L : IntermediateField ℚ K, L.FG ∧
      ∃ (b : Sp K ⟶ Sp (AlgebraicClosure L)) (v : space (AlgebraicClosure L) ⟶ space (AlgebraicClosure L)),
        IsFinite v ∧ IsDominant v ∧ v ≫ base _ = base _ ∧
        (v.lineMap (hyperplane _)).Isomorphic (hyperplane _ ^ d) ∧ ¬ SchemeDML v ∧
        f ≫ dropPlane b = dropPlane b ≫ v ∧
        ∀ i, ∃ m : Line (AlgebraicClosure L),
          (⇑(dropPlane b)) ⁻¹' m.carrier = (lines i).carrier := by
  classical
  have forms (i) : ∃ a : Triple K, a ≠ 0 ∧ zeroSet (linForm a) = (lines i).carrier := by
    obtain ⟨s,hs,he⟩ := (lines i).equation
    have := IsProjective.isProper (base K)
    have := QuasiCompact.compactSpace_of_compactSpace (base K)
    obtain ⟨p,_,hc⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := space K))
    obtain ⟨u,hu⟩ := Axes.exists_centered p hc
    obtain ⟨P,hP,hPs⟩ := section_form hu 1 s (by simpa using hs)
    obtain ⟨a,ha⟩ := exists_linear_row P hP
    have hset : zeroSet (linForm a) = (lines i).carrier := by
      rw [← ha]
      ext z
      change (¬ IsUnit (PSpace.poly P z)) ↔ _
      rw [hPs]
      exact he z
    refine ⟨a,?_,hset⟩
    intro hz
    apply (lines i).proper
    rw [← hset,hz]
    ext z
    change (¬ IsUnit (PSpace.poly (linForm 0) z)) ↔ _
    simp [linForm]
  choose a ha heq using forms
  let A := ⋃ i, range (a i)
  have hfin : A.Finite := Set.finite_iUnion fun i => Set.finite_range _
  obtain ⟨L,hLfg,haL,g,hg,he,hbad⟩ := descend_with_coefficients f hf bad A hfin
  let e := Sp.map (algebraMap L K)
  obtain ⟨v,hv,hev,down⟩ := plane_change_map (geomBase L) g hg
  have hb : ¬ SchemeDML v := fun h => hbad (scheme_down (base L) g hg _ (down h))
  obtain ⟨b,hb'⟩ := lift_plane_field e
  have hm := change_middle b (geomBase L) hv hf hev (by rw [hb']; exact he)
  obtain ⟨_,_,r,_,hp'⟩ := failure_expands v hv (fun h => hb (FieldDML.to_scheme _ _ _ h))
  have hd' := unique_degree f hp (change_weight v hp' b f hm)
  subst r
  refine ⟨L,hLfg,b,v,inferInstance,inferInstance,hv,hp',hb,hm,fun i => ?_⟩
  obtain ⟨m,hpre⟩ := descend_one_line L b hb' (a i) (ha i) (heq i)
    (fun j => haL (mem_iUnion.mpr ⟨i,mem_range_self j⟩))
  exact ⟨m,hpre⟩

theorem prescribed_lines (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (bad : ¬ SchemeDML f) {I : Type} [Finite I] (lines : I → Line K)
    (inv : ∀ i, (⇑f) ⁻¹' (lines i).carrier = (lines i).carrier) :
    ∃ L : IntermediateField ℚ K, L.FG ∧
      ∃ (b : Sp K ⟶ Sp (AlgebraicClosure L)) (v : space (AlgebraicClosure L) ⟶ space (AlgebraicClosure L)),
        IsFinite v ∧ IsDominant v ∧ v ≫ base _ = base _ ∧
        (v.lineMap (hyperplane _)).Isomorphic (hyperplane _ ^ d) ∧ ¬ SchemeDML v ∧
        f ≫ dropPlane b = dropPlane b ≫ v ∧
        ∀ i, ∃ m : Line (AlgebraicClosure L), (⇑v) ⁻¹' m.carrier = m.carrier ∧
          (⇑(dropPlane b)) ⁻¹' m.carrier = (lines i).carrier := by
  obtain ⟨L,hL,b,v,hfin,hdom,hv,hpv,hb,hm,h⟩ := descend_lines hf hp bad lines
  refine ⟨L,hL,b,v,hfin,hdom,hv,hpv,hb,hm,fun i => ?_⟩
  obtain ⟨m,hpre⟩ := h i
  exact ⟨m,(line_invariant_change b v f hm m (lines i) hpre).mp (inv i),hpre⟩

end DML.ProjectivePlane
