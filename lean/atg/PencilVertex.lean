module
public import PencilDegreeMap
public import ProjectionForms
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
private theorem section_value_add {K : Type} [Field K] (x : (space K).pt K)
    (hx : x.hom ≫ base K = 𝟙 _) (a b : Fin 3 → K) (r s : K) :
    x.eval (linearSection (r • a + s • b)) =
      r * x.eval (linearSection a) + s * x.eval (linearSection b) := by
  have he (c : Fin 3 → K) : x.eval (linearSection c) =
      ∑ i, c i * x.eval (PSpace.relX (Sp K) i) :=
    DML.Equations.evaluate _ _ _ _ hx
  simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

private theorem nonunit_at_support {K : Type} [Field K] {X : Scheme.{0}}
    (x : X.pt K) (t : X.Raw) : ¬ IsUnit (t x.support) ↔ x.eval t = 0 := by
  rw [Scheme.pt.eval_eq_zero_iff]
  exact mem_nonunits_iff.symm

set_option backward.isDefEq.respectTransparency false in
theorem line_through_avoiding {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (p : space K) (hp : IsClosed {p}) (S : Set (space K)) (hs : S.Finite)
    (hc : ∀ z ∈ S, IsClosed {z}) (hn : p ∉ S) :
    ∃ l : Line K, p ∈ l.carrier ∧ Disjoint l.carrier S := by
  classical
  obtain ⟨a,b,hab,hi⟩ := projection_forms p hp
  let P : (space K).pt K := ⟨pointOfClosedPoint (base K) p hp⟩
  have hP : P.support = p := pointOfClosedPoint_apply _ _ _ _
  have hPo : P.hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let Z (z : S) : (space K).pt K := ⟨pointOfClosedPoint (base K) z (hc z z.property)⟩
  have hZ (z : S) : (Z z).support = z := pointOfClosedPoint_apply _ _ _ _
  have hZo (z : S) : (Z z).hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let F (z : S) : Fin 2 → K := ![(Z z).eval (linearSection a), (Z z).eval (linearSection b)]
  have hF (z : S) : F z 0 ≠ 0 ∨ F z 1 ≠ 0 := by
    by_contra! hh
    have he : (z : space K) = p := (hab z).mp ⟨
      (hZ z) ▸ (nonunit_at_support (Z z) _).mpr hh.1,
      (hZ z) ▸ (nonunit_at_support (Z z) _).mpr hh.2⟩
    exact hn (he ▸ z.property)
  let G : Option S → Fin 2 → K := fun z => match z with
    | none => ![1,0]
    | some z => F z
  have hG (z : Option S) : ∃ w : Fin 2 → K, (dotProductBilin K K (G z)) w ≠ 0 := by
    have hg : G z 0 ≠ 0 ∨ G z 1 ≠ 0 := by
      cases z with
      | none => exact Or.inl one_ne_zero
      | some z => exact hF z
    rcases hg with h | h
    · exact ⟨Pi.single 0 1, by simpa [dotProductBilin, dotProduct_single_one] using h⟩
    · exact ⟨Pi.single 1 1, by simpa [dotProductBilin, dotProduct_single_one] using h⟩
  let := hs.to_subtype
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun z : Option S => dotProductBilin K K (G z)) hG
  have hw0 : w 0 ≠ 0 := by
    have h := hw none
    simpa [G, dotProductBilin, dotProduct, Fin.sum_univ_two] using h
  let c := w 0 • a + w 1 • b
  have hc' : c ≠ 0 := hi _ _ (Or.inl hw0)
  obtain ⟨l, hl⟩ := Line.of_combination c hc'
  have hpc : P.eval (linearSection c) = 0 := by
    have ha : P.eval (linearSection a) = 0 := (nonunit_at_support P _).mp
      (by rw [hP]; exact ((hab p).mpr rfl).1)
    have hb : P.eval (linearSection b) = 0 := (nonunit_at_support P _).mp
      (by rw [hP]; exact ((hab p).mpr rfl).2)
    rw [show c = _ from rfl, section_value_add P hPo, ha, hb]
    simp
  refine ⟨l, (hl p).mp ?_, Set.disjoint_left.mpr ?_⟩
  · rw [← hP]
    exact (nonunit_at_support P _).mpr hpc
  · intro z hz hzS
    let z' : S := ⟨z,hzS⟩
    have hh := (hl z).mpr hz
    change ¬ IsUnit (linearSection c (z' : space K)) at hh
    rw [← hZ z'] at hh
    have hh' := (nonunit_at_support (Z z') _).mp hh
    change (Z z').eval (linearSection (w 0 • a + w 1 • b)) = 0 at hh'
    rw [section_value_add _ (hZo z')] at hh'
    apply hw (some z')
    simpa [G, F, dotProductBilin, dotProduct, Fin.sum_univ_two, mul_comm] using hh'

theorem pencil_fixes_vertex {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] (p : space K) (hp : IsClosed {p})
    {d : ℕ} (h : Pencil f p d) : f p = p := by
  classical
  let S := ((⇑f) ⁻¹' {p}) \ {p}
  have hs : S.Finite := (f.finite_preimage_singleton p).sdiff
  have hc : ∀ z ∈ S, IsClosed {z} := by
    intro z hz
    exact IntegralFibers.reflects_closed f z (by
      have he : f z = p := hz.1
      rwa [he])
  have hn : p ∉ S := fun hp' => hp'.2 (mem_singleton _)
  obtain ⟨l, hl, hd⟩ := line_through_avoiding p hp S hs hc hn
  obtain ⟨m, hm, he, _⟩ := h l hl
  obtain ⟨z, hz, hz'⟩ := he.ge hm
  have hz'' : z = p := by
    by_contra hn'
    exact Set.disjoint_left.mp hd hz ⟨hz', by simpa using hn'⟩
  rwa [hz''] at hz'

end DML.ProjectivePlane
