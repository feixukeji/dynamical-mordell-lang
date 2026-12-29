import LineStrictDescent

/-! A full return at each maximal cycle on one invariant line
suffices for field DML, including after arbitrary extensions. -/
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

theorem geometric_line_strict (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (l : Line (AlgebraicClosure K)) (hl : (⇑g) ⁻¹' l.carrier = l.carrier) :
    ∃ p ∈ l.carrier, p ∈ maximalCycles g d ∧ StrictReturns g p d := by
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
  obtain ⟨z,hz,hzc,hst⟩ := line_scheme_strict hw hd (change_weight g gp b w hm) m hmi hbad
  obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary (AlgebraicClosure K) 0
  have hcy := maximal_down (base _) (base _) _ _ (plane_square b) g w hm
    (surface _) hg hw (ample _) hd gp y hy hzc
  exact hn ⟨dropPlane b z,hpre.ge hz,hcy,(strict_returns_change b g w hm hcy.1 d).mp hst⟩

open IsLocalRing

theorem geometric_line_full_returns (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (l : Line (AlgebraicClosure K)) (hl : (⇑g) ⁻¹' l.carrier = l.carrier)
    (hr : ∀ p ∈ l.carrier, p ∈ maximalCycles g d → ∃ n : ℕ, 0 < n ∧ (⇑g)^[n] p = p ∧
      localIdeal g p n ≤ maximalIdeal ((space (AlgebraicClosure K)).Os p)^(d^n)) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,hz,hzc,hst⟩ := geometric_line_strict f hf hd hp bad g hg he l hl
  obtain ⟨n,hn,hfix,hfull⟩ := hr z hz hzc
  exact hst n hn hfix hfull

variable [IsAlgClosed K]

theorem line_field_strict (bad : ¬ FieldDML (base K) f hf)
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) :
    ∃ p ∈ l.carrier, p ∈ maximalCycles f d ∧ StrictReturns f p d := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨g,hg,he,_⟩ := plane_change_map (geomBase K) f hf
  obtain ⟨m,hpre⟩ := line_change (geomBase K) l
  have hmi := (line_invariant_change _ f g he l m hpre).mpr hl
  obtain ⟨z,hz,hzc,hst⟩ := geometric_line_strict f hf hd hp bad g hg he m hmi
  obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary K 0
  have hcy := maximal_down (base K) (base _) _ _ (plane_square (geomBase K)) f g he
    (surface K) hf hg (ample K) hd hp y hy hzc
  exact ⟨dropPlane (geomBase K) z,hpre.ge hz,hcy,
    (strict_returns_change (geomBase K) f g he hcy.1 d).mp hst⟩

theorem line_full_returns (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hr : ∀ p ∈ l.carrier, p ∈ maximalCycles f d → ∃ n : ℕ, 0 < n ∧ (⇑f)^[n] p = p ∧
      localIdeal f p n ≤ maximalIdeal ((space K).Os p)^(d^n)) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,hz,hzc,hst⟩ := line_field_strict f hf hd hp bad l hl
  obtain ⟨n,hn,hfix,hfull⟩ := hr z hz hzc
  exact hst n hn hfix hfull

end DML.ProjectivePlane
