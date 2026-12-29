module

public import OrderedBig

/-! From subexponential multiplicity relative to the polarization
to the numerical gap, uniformly for all models at each stage. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem eventually_gap {d : ℕ} (hd : 1 < d) {M : ℕ → ℕ}
    (hm : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k))
    (a b : ℕ) :
    ∀ᶠ k in atTop, a * (2 * (M k + 1)) * (d+1) * b < d^k := by
  have hu : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def,Real.norm_eq_abs,abs_pow,Nat.abs_cast] using
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hd : 1 < (d : ℝ)))
  let c := (a:ℝ) * 2 * (d+1) * b
  filter_upwards [((hm.add hu).const_mul_left c).bound (by norm_num : (0:ℝ) < 1/2)] with k h
  have h' : c * (↑(M k) + 1) < (d:ℝ)^k := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,Nat.abs_cast] at h
    have hp : 0 < (d : ℝ)^k := by positivity
    exact (le_abs_self _).trans_lt (h.trans_lt (by linarith))
  have eq : c * (↑(M k) + 1) = (a:ℝ) * (2 * (↑(M k) + 1)) * (d+1) * b := by
    unfold c
    ring
  rw [eq] at h'
  exact_mod_cast h'

theorem general_of_big {K : Type} [Field K] {Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] (q : Y ⟶ Sp K) [IsProjective q] [Smooth q]
    (hb : Big (canonical q)) : LogGeneral q ∅ := by
  refine ⟨Y,𝟙 Y,⟨inferInstance,by rw [Category.id_comp]; infer_instance,
    Birat.id _,by rw [Category.id_comp,Set.preimage_empty]; exact snc_empty _⟩,?_⟩
  rw [Category.id_comp,Set.preimage_empty,logCanonical]
  have he := (LineBundle.Isomorphic.refl (canonical q)).mul boundaryLine_empty
  rw [mul_one] at he
  exact hb.of_isomorphic he.symm

theorem geom_general_of_big {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] {q : Y ⟶ Sp K} [IsProjective q] (w : SmoothN q 2)
    (hb : Big (canonical q)) : GeomLogGeneral q ∅ := by
  have := w.smooth
  have sq : IsPullback (geomProj q) (geomπ q) q (geomBase K) := .of_hasPullback ..
  have : IsIso (geomBase K) := by
    let e := RingEquiv.ofBijective (algebraMap K (AlgebraicClosure K))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨Sp.map e.symm.toRingHom,?_,?_⟩
    · change Sp.map e.toRingHom ≫ _ = _
      rw [← Sp.map_comp,show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
        RingHom.ext e.apply_symm_apply,Sp.map_id]
    · change _ ≫ Sp.map e.toRingHom = _
      rw [← Sp.map_comp,show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
        RingHom.ext e.symm_apply_apply,Sp.map_id]
  have := sq.isIso_fst_of_isIso
  have : Nonempty (geom q) := (geomProj q).surjective.nonempty
  have := isIntegral_of_isOpenImmersion (geomProj q)
  have : IsProjective (geomπ q) := IsProjective.of_isPullback sq inferInstance
  rw [GeomLogGeneral,Set.preimage_empty]
  exact general_of_big _ ((hb.pull_affine (geomProj q)).of_isomorphic
    (canonical_baseChange sq ⟨2,w.rdim⟩).symm)

end DML.Ramification
