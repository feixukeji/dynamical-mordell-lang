import FailingExtension

/-! Test the actual first return on a specified line.
A fixed strict point must give a periodic critical orbit for
the residue polynomial in every choice of equations. -/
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

include hf hd hp hl in
omit [IsFinite f] [IsDominant f] in
theorem scheme_boundary_obstruction (bad : ¬ SchemeDML f) : BoundaryObstruction f l d := by
  obtain ⟨L,hL,b,v,_,_,hv,hpv,hb,hcomm,h⟩ :=
    prescribed_lines hf hp bad (fun _ : Unit => l) (fun _ => hl)
  obtain ⟨m,hmi,hpre⟩ := h ()
  obtain ⟨E,hE,hAlg⟩ := fg_subfield (F := AlgebraicClosure L)
    (IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hL))
  exact boundary_obstruction_up b hcomm hpre
    (algebraic_boundary_obstruction hv hd hpv m hmi E hE hb)

omit [IsFinite f] [IsDominant f] [IsAlgClosed K] in
theorem geometric_boundary_obstruction (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (L : Line (AlgebraicClosure K)) (hi : (⇑g) ⁻¹' L.carrier = L.carrier) :
    BoundaryObstruction g L d := by
  obtain ⟨_,_,gp,F,_,_,_,b,w,_,_,hw,hm,hpw,hbad⟩ :=
    failing_plane_extension f hf hp bad g hg he
  obtain ⟨m,hpre⟩ := line_change b L
  have hmi := (line_invariant_change b g w hm L m hpre).mpr hi
  exact boundary_obstruction_down b hm hpre hg hw hd gp hi
    (scheme_boundary_obstruction hw hd hpw m hmi hbad)

include hf hd hp hl in
omit [IsFinite f] [IsDominant f] in
theorem field_boundary_obstruction (bad : ¬ FieldDML (base K) f hf) :
    BoundaryObstruction f l d := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨g,hg,he,_⟩ := plane_change_map (geomBase K) f hf
  obtain ⟨m,hpre⟩ := line_change (geomBase K) l
  have hmi := (line_invariant_change _ f g he l m hpre).mpr hl
  exact boundary_obstruction_down _ he hpre hf hg hd hp hl
    (geometric_boundary_obstruction hf hd hp bad g hg he m hmi)

def BoundaryTest (f : space K ⟶ space K) (l : Line K) (d : ℕ) : Prop :=
  ∀ p ∈ l.carrier, p ∈ exceptionalPoints f → StrictReturns f p d →
    f p = p ∧ ∃ B : BoundaryFrame f l p d, ¬ B.periodic

include hf hd in
omit [IsFinite f] [IsDominant f] in
theorem boundary_test (test : BoundaryTest f l d) : ¬ BoundaryObstruction f l d := by
  rintro ⟨p,hp',hm,hs,hper⟩
  obtain ⟨hfix,B,hB⟩ := test p hp' (maximal_subset _ _ hm) hs
  exact hB ((B.test hf hd hm.1 hfix).mp (hper hfix))

include hf hd hp hl in
omit [IsFinite f] [IsDominant f] in
theorem boundary_field (test : BoundaryTest f l d) : FieldDML (base K) f hf := by
  by_contra bad
  exact boundary_test hf hd l test (field_boundary_obstruction hf hd hp l hl bad)

omit [IsFinite f] [IsDominant f] [IsAlgClosed K] in
theorem geometric_boundary_field (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (L : Line (AlgebraicClosure K)) (hi : (⇑g) ⁻¹' L.carrier = L.carrier)
    (test : BoundaryTest g L d) : FieldDML (base K) f hf := by
  by_contra bad
  exact boundary_test hg hd L test
    (geometric_boundary_obstruction hf hd hp bad g hg he L hi)

end DML.ProjectivePlane
