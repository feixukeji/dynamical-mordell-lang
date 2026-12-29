import OAI.NumberTheory.Transcendence.Modularity.EC.Cursor
import OAI.NumberTheory.Transcendence.Modularity.EC.Charts

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Modularity

namespace DML.CubicField

variable {k : Type} [Field k] (E : EC k)

theorem generic_is_affine : (E.stalkPt E.generic).IsAff := by
  by_contra hn
  have he := (EC.Pt.zero_center_iff (E.stalkBase E.generic) (E.stalkPt E.generic)).mpr hn
  rw [E.atPt_stalkPt] at he
  exact (EC.Pt.ne_generic (0 : E.Pt)) he.symm

/-- Evaluation of the standard affine coordinate ring at the scheme's generic point. -/
def genericChart : E.toAffine.CoordinateRing →+* E.scheme.X.functionField :=
  (EC.Chart.exists_map E (E.stalkBase E.generic)
    (E.stalkPt E.generic).x (E.stalkPt E.generic).y
    (generic_is_affine E).eqn).choose

theorem genericChart_base :
    (genericChart E).comp (EC.Chart.inc E) = E.stalkBase E.generic :=
  (EC.Chart.exists_map E (E.stalkBase E.generic)
    (E.stalkPt E.generic).x (E.stalkPt E.generic).y
    (generic_is_affine E).eqn).choose_spec.1

theorem genericChart_x : genericChart E (EC.Chart.x E) = (E.stalkPt E.generic).x :=
  (EC.Chart.exists_map E (E.stalkBase E.generic)
    (E.stalkPt E.generic).x (E.stalkPt E.generic).y
    (generic_is_affine E).eqn).choose_spec.2.1

theorem genericChart_y : genericChart E (EC.Chart.y E) = (E.stalkPt E.generic).y :=
  (EC.Chart.exists_map E (E.stalkBase E.generic)
    (E.stalkPt E.generic).x (E.stalkPt E.generic).y
    (generic_is_affine E).eqn).choose_spec.2.2

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

lemma specTo_x {k R L : Type} [Field k] [CommRing R] [CommRing L] {E : EC k}
    {i : k →+* R} {j : k →+* L} {P : (E.map i).Pt} {Q : (E.map j).Pt}
    {f : R →+* L} (h : E.SpecTo i P j Q f) (hp : P.IsAff) : f P.x = Q.x := by
  have e := h.base
  subst j
  have he := EC.SpecTo.map_iff.mp h
  exact (hp.x_map f).symm.trans (congrArg EC.Pt.x he)

lemma specTo_y {k R L : Type} [Field k] [CommRing R] [CommRing L] {E : EC k}
    {i : k →+* R} {j : k →+* L} {P : (E.map i).Pt} {Q : (E.map j).Pt}
    {f : R →+* L} (h : E.SpecTo i P j Q f) (hp : P.IsAff) : f P.y = Q.y := by
  have e := h.base
  subst j
  have he := EC.SpecTo.map_iff.mp h
  exact (hp.y_map f).symm.trans (congrArg EC.Pt.y he)

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

variable {k L : Type} [Field k] [Field L] (E : EC k)
    (j : E.toAffine.CoordinateRing →+* L)

def chartPoint : (E.map (j.comp (EC.Chart.inc E))).Pt :=
  (EC.Chart.point E).map j

theorem chartPoint_aff : (chartPoint E j).IsAff := (EC.Chart.aff E).map j

/-- The map on function fields induced by a generic point in the affine chart
    restricts to the expected evaluation on coordinates. -/
theorem chartPoint_eval
    (h : E.atPt _ (chartPoint E j) = E.generic) :
    ∃ f : E.scheme.X.functionField →+* L, f.comp (genericChart E) = j := by
  let P := chartPoint E j
  let i := j.comp (EC.Chart.inc E)
  let f : E.scheme.X.functionField →+* L := (E.lift i P).evalOs' E.generic h
  have hs : E.SpecTo _ (E.stalkPt E.generic) _ P f := E.spec_stalk E.generic h
  have hx : f ((E.stalkPt E.generic).x) = P.x :=
    specTo_x hs (generic_is_affine E)
  have hy : f ((E.stalkPt E.generic).y) = P.y :=
    specTo_y hs (generic_is_affine E)
  refine ⟨f, EC.Chart.ring_ext E ?_ ?_ ?_⟩
  · rw [RingHom.comp_assoc, genericChart_base]
    exact hs.base
  · change f (genericChart E (EC.Chart.x E)) = j (EC.Chart.x E)
    rw [genericChart_x, hx]
    exact ((EC.Chart.aff E).x_map j).trans (congrArg j (EC.Chart.px E))
  · change f (genericChart E (EC.Chart.y E)) = j (EC.Chart.y E)
    rw [genericChart_y, hy]
    exact ((EC.Chart.aff E).y_map j).trans (congrArg j (EC.Chart.py E))

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

theorem chartPoint_generic {k L : Type} [Field k] [IsAlgClosed k] [Field L]
    (E : EC k) (j : E.toAffine.CoordinateRing →+* L)
    (hn : j (EC.Chart.x E) ∉ Set.range (j.comp (EC.Chart.inc E))) :
    E.atPt _ (chartPoint E j) = E.generic := by
  by_contra h
  obtain ⟨P, hP⟩ := E.exists_center _ h
  have hp := (P.center_iff (j.comp (EC.Chart.inc E)) (chartPoint E j)).mp hP.symm
  have he : chartPoint E j = P.map (j.comp (EC.Chart.inc E)) := by
    rw [EC.Pt.isAff_iff, not_not, sub_eq_zero] at hp
    exact hp
  have ha : P.IsAff := by
    have := chartPoint_aff E j
    rw [he] at this
    exact (EC.Pt.isAff_map_iff _).mp this
  apply hn
  refine ⟨P.x, ?_⟩
  change j (EC.Chart.inc E P.x) = j (EC.Chart.x E)
  have hx := congrArg EC.Pt.x he
  change ((EC.Chart.point E).map j).x = _ at hx
  rw [(EC.Chart.aff E).x_map j, EC.Chart.px, ha.x_map] at hx
  exact hx.symm

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

theorem chart_x_not_constant {k : Type} [Field k] (E : EC k) :
    EC.Chart.x E ∉ Set.range (EC.Chart.inc E) := by
  rintro ⟨a, ha⟩
  have he : EC.Chart.basis E (1, 0) = a • EC.Chart.basis E (0, 0) := by
    rw [EC.Chart.basis_x, EC.Chart.basis_zero, Algebra.smul_def, mul_one]
    exact ha.symm
  have hh := congrArg (fun z => (EC.Chart.basis E).repr z (1, 0)) he
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply] at hh
  norm_num at hh

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

/-- The scheme's function field is the fraction field of the affine cubic chart. -/
noncomputable def cubicFunctionField {k L : Type} [Field k] [IsAlgClosed k] [Field L]
    (E : EC k) [Algebra E.toAffine.CoordinateRing L]
    [IsFractionRing E.toAffine.CoordinateRing L] : E.scheme.X.functionField ≃+* L := by
  let A := E.toAffine.CoordinateRing
  let j := algebraMap A L
  have hn : j (EC.Chart.x E) ∉ Set.range (j.comp (EC.Chart.inc E)) := by
    rintro ⟨a, ha⟩
    apply chart_x_not_constant E
    refine ⟨a, ?_⟩
    apply IsFractionRing.injective A L
    exact ha
  have h := chartPoint_generic E j hn
  let f := (chartPoint_eval E j h).choose
  have hf : f.comp (genericChart E) = j := (chartPoint_eval E j h).choose_spec
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
    refine ⟨genericChart E a / genericChart E b, ?_⟩
    rw [map_div₀, show f (genericChart E a) = j a from RingHom.congr_fun hf a,
      show f (genericChart E b) = j b from RingHom.congr_fun hf b]
    apply (div_eq_iff ?_).2
    · exact hab.symm
    · exact (map_ne_zero_iff j (IsFractionRing.injective A L)).mpr (nonZeroDivisors.ne_zero b.property)
  exact RingEquiv.ofBijective f ⟨f.injective, hs⟩

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

theorem cubicFunctionField_chart {k L : Type} [Field k] [IsAlgClosed k] [Field L]
    (E : EC k) [Algebra E.toAffine.CoordinateRing L]
    [IsFractionRing E.toAffine.CoordinateRing L] :
    (cubicFunctionField (L := L) E).toRingHom.comp (genericChart E) =
      algebraMap E.toAffine.CoordinateRing L := by
  unfold cubicFunctionField
  dsimp only
  let A := E.toAffine.CoordinateRing
  let j := algebraMap A L
  have hn : j (EC.Chart.x E) ∉ Set.range (j.comp (EC.Chart.inc E)) := by
    rintro ⟨a, ha⟩
    apply chart_x_not_constant E
    refine ⟨a, ?_⟩
    apply IsFractionRing.injective A L
    exact ha
  exact (chartPoint_eval E j (chartPoint_generic E j hn)).choose_spec

end DML.CubicField


namespace DML.CubicField
open OAI.NumberTheory.Transcendence.Modularity

theorem cubicFunctionField_base {k L : Type} [Field k] [IsAlgClosed k] [Field L]
    (E : EC k) [Algebra E.toAffine.CoordinateRing L]
    [IsFractionRing E.toAffine.CoordinateRing L] (a : k) :
    cubicFunctionField (L := L) E (E.stalkBase E.generic a) =
      algebraMap E.toAffine.CoordinateRing L (EC.Chart.inc E a) := by
  have h := RingHom.congr_fun (cubicFunctionField_chart (L := L) E) (EC.Chart.inc E a)
  have he := RingHom.congr_fun (genericChart_base E) a
  change genericChart E (EC.Chart.inc E a) = E.stalkBase E.generic a at he
  rw [← he]
  exact h

end DML.CubicField
