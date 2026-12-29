module

public import PencilDegreeMap
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem direction_degree (u : source K ⟶ source K) (hu : u ≫ lineBase K = lineBase K)
    (d : ℕ) (hd : 0 < d)
    (he : degree (u.lineMap (PSpace.relO1 (Sp K) (Fin 2))) = (d : ℤ)) :
    letI := Line.integral_source K
    IsFinite u ∧ ∃ _ : IsDominant u, coverDegree u = d := by
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp K)))
  have : Smooth (lineBase K) := (Line.source_smooth K).smooth
  have : SmoothOfRelativeDimension 1 (lineBase K) :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
      ⟨inferInstance, (Line.source_smooth K).rdim⟩
  have : IsProper (u ≫ lineBase K) := by rw [hu]; exact IsProjective.isProper _
  have : IsProper u := IsProper.of_comp u (lineBase K)
  have ha : (PSpace.relO1 (Sp K) (Fin 2)).IsAmple := by
    have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
    exact (PSpace.isVeryAmple_relO1 (Fin 2) (Sp K)).isAmple
  have nc : ∃ x y : source K, u x ≠ u y := by
    by_contra! h
    have hh := DML.Numeric.degree_zero_of_constant (lineBase K) (Line.source_dim K) u ha h
    rw [he] at hh
    omega
  have : IsFinite u := Lang.curve_finMap (lineBase K) u nc
  have : IsDominant u := by
    let η := genericPoint (source K)
    have he' : u η = η := by
      by_contra hn
      have hl : u η < η := lt_iff_le_not_ge.mpr
        ⟨genericPoint_specializes _, fun h => hn
          ((show u η ⤳ η from h).antisymm (genericPoint_specializes _)).eq⟩
      have hh := height_strictMono hl ((lineBase K).height_lt_top _)
      rw [height_image (lineBase K) u] at hh
      exact lt_irrefl _ hh
    constructor
    intro x
    exact (genericPoint_specializes x).mem_closed isClosed_closure (subset_closure ⟨η,he'⟩)
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (u x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have hh := flat_projection (lineBase K) (Line.source_dim K) (lineBase K)
    (Line.source_dim K) u hu (PSpace.relO1 (Sp K) (Fin 2))
  rw [degree_relO1_line K, mul_one, he] at hh
  exact ⟨inferInstance,inferInstance, by exact_mod_cast hh.symm⟩

theorem direction_iso (u : source K ⟶ source K) (hu : u ≫ lineBase K = lineBase K)
    (he : degree (u.lineMap (PSpace.relO1 (Sp K) (Fin 2))) = 1) : IsIso u := by
  have := Line.integral_source K
  obtain ⟨hf,hd,hdeg⟩ := direction_degree u hu 1 (by decide) (by simpa using he)
  let _ := hf
  let _ := hd
  have : Smooth (lineBase K) := (Line.source_smooth K).smooth
  exact degree_one_iso (normal_of_smooth (lineBase K)) u hdeg.le

end DML.ProjectivePlane
