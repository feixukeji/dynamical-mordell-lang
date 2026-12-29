import LineExcessDescent
import DefectAscent

/-! An invariant line with no exceptional point suffices for DML
over arbitrary extensions. The line may first be defined over the
algebraic closure. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Extension
attribute [local instance] integral
variable {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hd hp

theorem geometric_line_obstruction (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (l : Line (AlgebraicClosure K)) (hl : (⇑g) ⁻¹' l.carrier = l.carrier) :
    PeriodicExcess g l d ∧ (l.carrier ∩ exceptionalPoints g).Nonempty := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have gp := change_weight f hp _ g he
  by_contra hn
  apply bad
  apply FieldDML.of_extension
  intro L _ e
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨v,hv,ev,down⟩ := plane_change_map e f hf
  apply down
  obtain ⟨w,hw,ew,down'⟩ := plane_change_map (geomBase L) v hv
  apply scheme_down (base L) v hv (geomBase L)
  apply down'
  obtain ⟨b,hb⟩ := lift_plane_field (geomBase L ≫ e)
  have eh : w ≫ dropPlane (b ≫ geomBase K) = dropPlane (b ≫ geomBase K) ≫ f := by
    have h₁ : w ≫ dropPlane (geomBase L) = dropPlane (geomBase L) ≫ v := ew
    have h₂ : v ≫ dropPlane e = dropPlane e ≫ f := ev
    rw [hb,← drop_comp,← Category.assoc,h₁,Category.assoc,h₂,Category.assoc]
  have hm := change_middle b (geomBase K) hg hw he eh
  by_contra hbad
  obtain ⟨_,_,_⟩ := failure_expands w hw (fun h => hbad (FieldDML.to_scheme _ _ _ h))
  obtain ⟨m,hpre⟩ := line_change b l
  have hmi := (line_invariant_change b g w hm l m hpre).mpr hl
  obtain ⟨hex,z,hz,hzc⟩ := line_scheme_obstruction hw hd (change_weight g gp b w hm) m hmi hbad
  obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary (AlgebraicClosure K) 0
  exact hn ⟨(excess_change b g w hm hg hw hd gp l m hpre).mp hex,
    dropPlane b z,hpre.ge hz,exceptional_down (base _) (base _) _ _ (plane_square b)
      g hg w hw hm (surface _) (ample _) hd gp y hy hzc⟩

theorem geometric_line_field (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (l : Line (AlgebraicClosure K)) (hl : (⇑g) ⁻¹' l.carrier = l.carrier)
    (hn : Disjoint l.carrier (exceptionalPoints g)) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,z,hz,he'⟩ := geometric_line_obstruction f hf hd hp bad g hg he l hl
  exact disjoint_left.mp hn hz he'

variable [IsAlgClosed K]

theorem line_field_obstruction (bad : ¬ FieldDML (base K) f hf)
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) :
    PeriodicExcess f l d ∧ (l.carrier ∩ exceptionalPoints f).Nonempty := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨g,hg,he,_⟩ := plane_change_map (geomBase K) f hf
  obtain ⟨m,hpre⟩ := line_change (geomBase K) l
  have hmi := (line_invariant_change _ f g he l m hpre).mpr hl
  obtain ⟨hex,z,hz,hzc⟩ := geometric_line_obstruction f hf hd hp bad g hg he m hmi
  obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary K 0
  exact ⟨(excess_change _ f g he hf hg hd hp l m hpre).mp hex,
    dropPlane (geomBase K) z,hpre.ge hz,exceptional_down (base K) (base _) _ _
      (plane_square (geomBase K)) f hf g hg he (surface K) (ample K) hd hp y hy hzc⟩

theorem line_field (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hn : Disjoint l.carrier (exceptionalPoints f)) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,z,hz,he⟩ := line_field_obstruction f hf hd hp bad l hl
  exact disjoint_left.mp hn hz he

theorem line_no_critical_cycle_field (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (u : source K ⟶ source K) (he : u ≫ l.incl = l.incl ≫ f)
    (hn : ∀ y : source K, IsClosed {y} → ∀ n : ℕ, 0 < n → (⇑u)^[n] y = y → u.EtaleAt y) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨y,hy,hne,n,hn',he'⟩ := excess_critical hf hp l hl u he
    (line_field_obstruction f hf hd hp bad l hl).1
  exact hne (hn y hy n hn' he')

end DML.ProjectivePlane
