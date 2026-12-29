import RelativePicardP1
import RelativeFactor
import DirectionMap

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Picard DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)

include w in
omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsProjective ρ] in
theorem section_prime_data (s : B ⟶ X) [IsClosedImmersion s] :
    Order.height (s (genericPoint B)) = 1 ∧ range (⇑s) = closure {s (genericPoint B)} := by
  refine ⟨?_,?_⟩
  · rw [s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint B)
      (fun z => genericPoint_specializes z)).symm.trans (dim_curve w))
  · have h := (genericPoint_spec B).image s.continuous
    rw [image_univ,s.isClosedMap.isClosed_range.closure_eq] at h
    exact h.symm

include π dim in
omit [IsAlgClosed K] [CharZero K] [IsProjective π] in
theorem section_disjoint_line_trivial (s t : B ⟶ X) [IsClosedImmersion s]
    (hx : Order.height (s (genericPoint B)) = 1)
    (hr : range (⇑s) = closure {s (genericPoint B)})
    (hd : Disjoint (range (⇑s)) (range (⇑t))) :
    (t.lineMap (primeLine (s (genericPoint B)))).Isomorphic 1 := by
  let x := s (genericPoint B)
  have h := rank_two π dim
  have hreg : (t.lineMap (primeLine x)).Reg (t.rawMap (primeEquation x)) :=
    ((prime_curve_cut π dim x hx).reg).pull t
  have hu : IsUnit (t.rawMap (primeEquation x)) := by
    apply Pi.isUnit_iff.mpr
    intro y
    apply (t.isUnit_rawMap _ _).mpr
    apply (prime_equation_unit h hx (t y)).mpr
    intro he
    exact Set.disjoint_left.mp hd (hr.ge he) (mem_range_self y)
  exact (show (1 : B.Line).Isomorphic (t.lineMap (primeLine x)) from
    ⟨hu.unit,(mul_one _).trans hreg.eq_principalLine.symm⟩).symm

variable (s₀ s₁ s₂ : B ⟶ X) [IsClosedImmersion s₀] [IsClosedImmersion s₁]
    (h₀ : s₀ ≫ p = 𝟙 _) (h₁ : s₁ ≫ p = 𝟙 _) (h₂ : s₂ ≫ p = 𝟙 _)
    (h01 : Disjoint (range (⇑s₀)) (range (⇑s₁)))
    (h02 : Disjoint (range (⇑s₀)) (range (⇑s₂))) (h12 : Disjoint (range (⇑s₁)) (range (⇑s₂)))
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))

include dim w hp h₀ h₁ h₂ h01 h02 h12 he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem three_sections_map :
    ∃ b : X ⟶ source K, b ≫ lineBase K = π ∧
      (b.lineMap (lineBundle K)).Isomorphic (primeLine (s₀ (genericPoint B))) := by
  classical
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s₀ y,by
    rw [← Scheme.Hom.comp_apply,h₀]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  let x₀ := s₀ (genericPoint B)
  let x₁ := s₁ (genericPoint B)
  let S₀ := primeLine x₀
  let S₁ := primeLine x₁
  obtain ⟨hx₀,hr₀⟩ := section_prime_data ρ w s₀
  obtain ⟨hx₁,hr₁⟩ := section_prime_data ρ w s₁
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  obtain ⟨N,m,hS₁⟩ := relative_picard_of_p1 π dim ρ w p hp s₀ h₀ hx₀ hr₀ e he S₁
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  obtain ⟨_,hm,_⟩ := relative_coordinates_actual π dim ρ w p hp s₀ h₀ hx₀ hr₀ m N hS₁ hy
  have hsf := fibre_section_intersection π dim ρ w (dim_curve w) p hp s₁ h₁ hx₁ hr₁ y hy
  change intersection π dim S₁ (p.lineMap (cartierLine (incl y).ker)) = 1 at hsf
  have hm' : m = 1 := hm.symm.trans hsf
  rw [hm',zpow_one] at hS₁
  have htr₀ := section_disjoint_line_trivial π dim s₀ s₂ hx₀ hr₀ h02
  have htr₁ := section_disjoint_line_trivial π dim s₁ s₂ hx₁ hr₁ h12
  have hsN := hS₁.pull s₂
  rw [map_mul,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,h₂,Scheme.Hom.id_lineMap] at hsN
  have hN : N.Isomorphic 1 := by
    have hh := (htr₀.mul (LineBundle.Isomorphic.refl N)).symm.trans (hsN.trans htr₁)
    rwa [one_mul] at hh
  have hS : S₁.Isomorphic S₀ := by
    have hh := hN.pull p
    rw [map_one] at hh
    exact hS₁.symm.trans ((LineBundle.Isomorphic.refl S₀).mul hh |>.trans (by rw [mul_one]))
  obtain ⟨u,hu⟩ := hS
  let v : X.Rawˣ := u
  let t := v.val * primeEquation x₁
  have ht : S₀.Reg t := by
    rw [← hu]
    apply reg_principal_mul.mpr
    exact (prime_curve_cut π dim x₁ hx₁).reg
  let a : Fin 2 → X.Raw := ![primeEquation x₀,t]
  have hA : S₀.Generates a := by
    refine ⟨fun j => ?_,fun z => ?_⟩
    · fin_cases j
      · exact (prime_curve_cut π dim x₀ hx₀).reg
      · exact ht
    · by_cases hz : IsUnit (primeEquation x₀ z)
      · exact ⟨0,hz⟩
      · have hz₀ : z ∈ closure {x₀} :=
          not_not.mp (mt ((prime_equation_unit (rank_two π dim) hx₀ z).mpr) hz)
        have hz₁ : z ∉ closure {x₁} := fun h =>
          Set.disjoint_left.mp h01 (hr₀.ge hz₀) (hr₁.ge h)
        refine ⟨1,?_⟩
        change IsUnit (v.val z * primeEquation x₁ z)
        exact ((Pi.isUnit_iff.mp v.isUnit) z).mul
          ((prime_equation_unit (rank_two π dim) hx₁ z).mpr hz₁)
  let b := directionMap π a hA
  exact ⟨b,prod.lift_fst ..,directionMap_pull π hA⟩

end DML.Ramification
