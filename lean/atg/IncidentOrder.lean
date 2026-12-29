module

public import PencilDegreeMap
public import ProjectionForms
public import LineThrough

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

private theorem incident_hyperplane {K : Type} [Field K] [IsAlgClosed K]
    (p q : space K) (hp : IsClosed {p}) (hq : IsClosed {q}) :
    ∃ c : Fin 3 → K, ∃ _ : c ≠ 0,
      ¬ IsUnit (linearSection c p) ∧ ¬ IsUnit (linearSection c q) := by
  classical
  let a : (space K).pt K := ⟨pointOfClosedPoint (base K) p hp⟩
  let b : (space K).pt K := ⟨pointOfClosedPoint (base K) q hq⟩
  have ha : a.support = p := pointOfClosedPoint_apply ..
  have hb : b.support = q := pointOfClosedPoint_apply ..
  have hao : a.hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp ..
  have hbo : b.hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp ..
  let v := PSpace.relX (Sp K) (ι := Fin 3)
  let A : Fin 2 → Fin 3 → K := ![fun i => a.eval (v i), fun i => b.eval (v i)]
  obtain ⟨c,hc,hs⟩ := DML.Equations.dependent (by decide : 2 < 3) A
  have hca : a.eval (linearSection c) = 0 := by
    change a.eval (DML.Equations.combination (base K) v c) = 0
    rw [DML.Equations.evaluate _ _ _ _ hao]
    exact hs 0
  have hcb : b.eval (linearSection c) = 0 := by
    change b.eval (DML.Equations.combination (base K) v c) = 0
    rw [DML.Equations.evaluate _ _ _ _ hbo]
    exact hs 1
  refine ⟨c,hc,?_,?_⟩
  · have hh := (Scheme.pt.eval_eq_zero_iff a _).mp hca
    rw [ha] at hh
    exact mem_nonunits_iff.mp hh
  · have hh := (Scheme.pt.eval_eq_zero_iff b _).mp hcb
    rw [hb] at hh
    exact mem_nonunits_iff.mp hh

set_option maxHeartbeats 1200000 in
theorem pencil_of_incident_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p})
    (h : ∀ a : Fin 3 → K, ¬ IsUnit (linearSection a p) →
      f.rawMap (linearSection a) p ∈ maximalIdeal ((space K).Os p)^d) :
    Pencil f p d := by
  classical
  have hfp (a : Fin 3 → K) (ha : ¬ IsUnit (linearSection a p)) :
      ¬ IsUnit (linearSection a (f p)) := by
    have hh := (Ideal.pow_le_self (I := maximalIdeal ((space K).Os p)) (by omega : d ≠ 0)) (h a ha)
    exact fun hu => mem_nonunits_iff.mp hh ((f.isUnit_rawMap _ p).mpr hu)
  obtain ⟨a,b,hab,_⟩ := projection_forms p hc
  have hfix : f p = p := (hab _).mp
    ⟨hfp a ((hab p).mpr rfl).1, hfp b ((hab p).mpr rfl).2⟩
  have := Line.integral_source K
  intro l hl
  obtain ⟨z,hz⟩ := hl
  have := l.closed_immersion
  have hz' : IsClosed {z} := IntegralFibers.reflects_closed l.incl z (hz.symm ▸ hc)
  obtain ⟨w,hw,hwc⟩ := Line.second_point z hz'
  have hq : IsClosed {f (l.incl w)} := by
    have hh : IsClosed {l.incl w} := by simpa using l.incl.isClosedMap _ hwc
    simpa using f.isClosedMap _ hh
  obtain ⟨c,hc0,hcp,hcq⟩ := incident_hyperplane p (f (l.incl w)) hc hq
  obtain ⟨m,hm⟩ := Line.of_combination c hc0
  have hpm : p ∈ m.carrier := (hm p).mp hcp
  let s := linearSection c
  have hs : (hyperplane K).Reg s :=
    DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _
  have horder : (l.incl ≫ f).rawMap s z ∈ maximalIdeal ((source K).Os z)^d := by
    have hh := h c hcp
    have hh' : l.incl.mapOs' z p hz (f.rawMap s p) ∈
        maximalIdeal ((source K).Os z)^d := by
      have hm' := Ideal.mem_map_of_mem (l.incl.mapOs' z p hz) hh
      rw [Ideal.map_pow] at hm'
      let _ := (l.incl.mapOs' z p hz).toAlgebra
      exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le _) _ hm'
    have he : (l.incl ≫ f).rawMap s z = l.incl.mapOs' z p hz (f.rawMap s p) := by
      subst p
      rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, Scheme.Hom.rawMap_apply,
        Scheme.Hom.mapOs'_rfl]
    rwa [he]
  have hunit : ¬ IsUnit ((l.incl ≫ f).rawMap s w) := by
    intro hu
    exact hcq (((l.incl ≫ f).isUnit_rawMap s w).mp hu)
  have hzero := section_zero_of_order_and_nonunit (lineBase K) (Line.source_smooth K)
    _ d (by
      rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply,
        degree_congr (lineBase K) (Line.source_dim K) (hp.pull l.incl),
        map_pow, DML.Numeric.power_degree (lineBase K) (Line.source_dim K), l.degree_one]
      simp : degree ((l.incl ≫ f).lineMap (hyperplane K)) = (d:ℤ))
    (hs.pull _) hz' hw horder hunit
  have hsub : range (l.incl ≫ f) ⊆ m.carrier := by
    exact l.contained m hm f hzero
  have he := line_image_eq f l m hsub
  have := m.closed_immersion
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl m.incl
    l.over m.over l.pull m.pull hsub
  refine ⟨m,hpm,he,u,hfin,hdom,?_,hu,hdeg⟩
  calc
    u ≫ lineBase K = u ≫ m.incl ≫ base K := by rw [m.over]
    _ = lineBase K := by rw [← Category.assoc,hu,Category.assoc,hf,l.over]

end DML.ProjectivePlane
