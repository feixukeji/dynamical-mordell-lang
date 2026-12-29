import SystemObstruction
import SystemBaseChange

/-! A zero residue period at a strict return is a necessary
condition for a field counterexample, on any specified geometric
invariant line. -/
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
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate

include hf hd hp hl in
theorem scheme_system_obstruction (S : BoundarySystem f l d hl) (bad : ¬ SchemeDML f) :
    SystemObstruction l hl S := by
  obtain ⟨L,hL,b,v,_,_,hv,hpv,hb,hcomm,h⟩ :=
    prescribed_lines hf hp bad (fun _ : Unit => l) (fun _ => hl)
  obtain ⟨m,hmi,hpre⟩ := h ()
  obtain ⟨E,hE,hAlg⟩ := fg_subfield (F := AlgebraicClosure L)
    (IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hL))
  obtain ⟨T⟩ := system_exists hv hd hpv m hmi
  obtain ⟨p,hstrict,n,hn,hzero⟩ := algebraic_system_obstruction hv hd hpv m hmi E hE T hb
  let e := boundaryLabelEquiv b hv hf hcomm hd hpv m l hmi hl hpre
  let z := e.symm p
  obtain ⟨U,hU⟩ := lift_boundary_system b hv hf hcomm hd hpv m l hmi hl hpre T
  have he : e z = p := e.apply_symm_apply p
  have hval : dropPlane b z.val = p.val := congrArg Subtype.val he
  have hstrict' : StrictReturns f z.val d :=
    (strict_returns_change b v f hcomm (z := z.val) (hval.symm ▸ p.property.2.1) d).mpr (by rw [hval]; exact hstrict)
  have hper : U.step^[n] (0,z) = (0,z) := (hU n z).mp (by change T.step^[n] (0,e z) = _; rwa [he])
  exact SystemObstruction.change hf hd l hl (S := U) ⟨z,hstrict',n,hn,hper⟩

omit [IsAlgClosed K] [IsFinite f] [IsDominant f] in
theorem geometric_system_obstruction
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K)) [IsFinite g] [IsDominant g]
    (hg : g ≫ base _ = base _) (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (L : Line (AlgebraicClosure K)) (hi : (⇑g) ⁻¹' L.carrier = L.carrier)
    (S : BoundarySystem g L d hi) (bad : ¬ FieldDML (base K) f hf) :
    SystemObstruction L hi S := by
  obtain ⟨_,_,gp,F,_,_,_,b,w,_,_,hw,hm,hpw,hbad⟩ := failing_plane_extension f hf hp bad g hg he
  obtain ⟨m,hpre⟩ := line_change b L
  have hmi := (line_invariant_change b g w hm L m hpre).mpr hi
  obtain ⟨T,hT⟩ := lift_boundary_system b hg hw hm hd gp L m hi hmi hpre S
  obtain ⟨z,hstrict,n,hn,hzero⟩ := scheme_system_obstruction hw hd hpw m hmi T hbad
  let e := boundaryLabelEquiv b hg hw hm hd gp L m hi hmi hpre
  have he' : (e z).val = dropPlane b z.val := rfl
  refine ⟨e z,?_,n,hn,(hT n z).mpr hzero⟩
  rw [he']
  exact (strict_returns_change b g w hm (z := z.val) (he' ▸ (e z).property.2.1) d).mp hstrict

omit [IsAlgClosed K] [IsFinite f] [IsDominant f] in
theorem geometric_system_field
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K)) [IsFinite g] [IsDominant g]
    (hg : g ≫ base _ = base _) (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (L : Line (AlgebraicClosure K)) (hi : (⇑g) ⁻¹' L.carrier = L.carrier)
    (S : BoundarySystem g L d hi) (test : ¬ SystemObstruction L hi S) :
    FieldDML (base K) f hf := by
  by_contra bad
  exact test (geometric_system_obstruction hf hd hp g hg he L hi S bad)

end DML.ProjectivePlane
