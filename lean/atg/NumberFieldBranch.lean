module

public import BranchModel

/-! The degree growth and the geometric exclusion contradict each
other on the actual layers. A presentation over a different algebraic
closure is identified before applying the geometric theorem. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]

theorem ArithmeticCandidate.no_generated_branch
    (t : ArithmeticCandidate) (ht : Algebra.trdeg ℚ t.K = Algebra.trdeg ℚ L)
    (h : BranchModel L Y t.r.c.π t.r.c.f) :
    False := by
  obtain ⟨hpr,H,d,ha,hd,hp,p,j,σ,g,sq,w,he,hg,x,hx,hi,hself,M,hm,hsmall⟩ := h
  have := IsProjective.isProper t.r.c.π
  have := w.smooth
  have : IsProjective p := IsProjective.of_isPullback sq hpr
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (Sp.map σ))
  have hdim := (Extension.dimension t.r.c.π _ _ _ sq).trans t.r.c.dim
  obtain ⟨e,a,_,_,pb,haj⟩ := compare_generated t.fg ht sq
  let r := geomProj t.r.c.π
  have : IsAffineHom r := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback t.r.c.π (geomBase t.K)).flip
    (inferInstance : IsAffineHom (geomBase t.K))
  let u := t.geometricMap
  have eq : g ≫ a = a ≫ u := by
    apply (IsPullback.of_hasPullback t.r.c.π (geomBase t.K)).hom_ext
    · have eu : u ≫ r = r ≫ t.r.c.f :=
        (Extension.square t.r.c.π t.r.c.f t.r.c.over (geomBase t.K)).w.symm
      change (g ≫ a) ≫ r = (a ≫ u) ≫ r
      rw [Category.assoc,Category.assoc,eu,← Category.assoc a r,
        show a ≫ r = j from haj,he]
    · have eu : u ≫ geomπ t.r.c.π = geomπ t.r.c.π := Extension.over ..
      change (g ≫ a) ≫ geomπ t.r.c.π = (a ≫ u) ≫ geomπ t.r.c.π
      rw [Category.assoc,Category.assoc,eu,pb.w,← Category.assoc,hg]
  let y (i : ℕ) := inv a (t.layerPoint i)
  have ey (i) : a (y i) = t.layerPoint i := by
    unfold y
    rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id]; rfl
  have ht (i) := transport_prime pb (y i)
    (by rw [ey]; exact t.layerPoint_height i)
    (by rw [ey]; exact t.layerPoint_low i) (ha.pull_affine r)
  have hstep (i) : g (y (i+1)) = y i := by
    apply a.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,eq,Scheme.Hom.comp_apply,ey,ey]
    exact t.layerPoint_step _
  have hj : Function.Injective y := fun i k h => t.layerPoint_injective
    ((ey i).symm.trans ((congrArg a h).trans (ey k)))
  apply exclude_prime_chain hdim g hg (ha.pull_affine j) hd (pull_polarization j he hp)
    hx hi hself hm hsmall y (fun i => (ht i).1) hj hstep (fun i => (ht i).2.1)
  apply tendsto_atTop_mono _ (t.layer_degree_growth ha hd hp)
  intro i
  have hle := (ht i).2.2
  rw [ey] at hle
  have hj' : a.lineMap (r.lineMap H) = j.lineMap H := by
    change (a.lineMap.comp r.lineMap) H = _
    rw [← Scheme.Hom.comp_lineMap,show a ≫ r = j from haj]
  rw [hj'] at hle
  exact hle

theorem generated_rational {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (fg : (⊤ : IntermediateField ℚ K).FG) (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (h : BranchModel L Y π f) (v : sectionsOf π) (z : Sp K)
    (T : Set X) (hc : IsClosed T) : Visits f (v.val z) T := by
  have := IsProjective.isQuasiProjective π
  have := qp_noetherian π
  by_cases hdom : IsDominant f
  · by_contra bad
    obtain ⟨c,hc',hb⟩ := candidate_of_normal_orbit_over π dim (normal_of_smooth π) f hf
      _ T hc bad (fun _ q g => BranchModel L Y q g) (fun k hk => h.iterate k hk)
    obtain ⟨v',z',hz⟩ := hc' ⟨v,z,rfl⟩
    let t : ArithmeticCandidate := ⟨K,fg,c,v',z',hz⟩
    exact t.no_generated_branch ht hb
  · exact nondominant_surface f dim hdom _ T hc

variable [Algebra.IsAlgebraic ℚ L]

theorem ArithmeticCandidate.no_number_field_branch
    (t : ArithmeticCandidate) [NumberField t.K] (h : BranchModel L Y t.r.c.π t.r.c.f) :
    False := by
  exact t.no_generated_branch ((algebraic_trdeg ℚ t.K).trans (algebraic_trdeg ℚ L).symm) h

theorem branch_rational {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (h : BranchModel L Y π f) (v : sectionsOf π) (z : Sp K)
    (T : Set X) (hc : IsClosed T) : Visits f (v.val z) T := by
  exact generated_rational (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K))
    ((algebraic_trdeg ℚ K).trans (algebraic_trdeg ℚ L).symm) π dim f hf h v z T hc

end DML
