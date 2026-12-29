module

public import ComponentEtale
public import ExtensionDim

/-! The finite fibre product carrying a specified tuple of
geometric points. Étaleness of every sheet implies étaleness of
the common map at that tuple, also after normalization. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order
open OAI.NumberTheory.Vojta.Geometry

variable {W A B T : Scheme.{0}}

theorem tuple_product (f : A ⟶ B) [IsFinite f] (b : W ⟶ B)
    {r : ℕ} (a : Fin r → (W ⟶ A)) (ha : ∀ i, a i ≫ f = b) :
    ∃ (T : Scheme.{0}) (g : T ⟶ B) (v : Fin r → (T ⟶ A)) (z : W ⟶ T),
      IsFinite g ∧ (∀ i, v i ≫ f = g) ∧ z ≫ g = b ∧ (∀ i, z ≫ v i = a i) ∧
      ∀ t, (∀ i, f.EtaleAt (v i t)) → g.EtaleAt t := by
  induction r with
  | zero =>
    exact ⟨B,𝟙 _,Fin.elim0,b,inferInstance,fun i => Fin.elim0 i,Category.comp_id _,
      fun i => Fin.elim0 i,fun _ _ => Scheme.Hom.etaleAt _ _⟩
  | succ r ih =>
    obtain ⟨T,g,v,z,_,hv,hg,hz,het⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    let i := pullback.fst f g
    let j := pullback.snd f g
    let u : Fin (r+1) → (pullback f g ⟶ A) := Fin.cons i (fun k => j ≫ v k)
    let m := pullback.lift (a 0) z ((ha 0).trans hg.symm)
    have hmi : m ≫ i = a 0 := pullback.lift_fst ..
    have hmj : m ≫ j = z := pullback.lift_snd ..
    refine ⟨_,j ≫ g,u,m,inferInstance,?_,by rw [← Category.assoc,hmj,hg],?_,?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => exact pullback.condition
      | succ k => change (j ≫ v k) ≫ f = _; rw [Category.assoc,hv]
    · intro k
      cases k using Fin.cases with
      | zero => exact hmi
      | succ k => change m ≫ j ≫ v k = _; rw [← Category.assoc,hmj,hz]
    · intro t h
      have hj : j.EtaleAt t :=
        Scheme.Hom.EtaleAt.baseChange (IsPullback.of_hasPullback f g) (h 0)
      exact hj.comp (het _ (fun k => h k.succ))

variable {K : Type} [Field K] [CharZero K]

theorem normalize_curve [AlgebraicGeometry.IsIntegral W] (q : W ⟶ Sp K)
    [IsProjective q] (hd : topologicalKrullDim W = 1) :
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (p : D ⟶ W),
      IsFinite p ∧ Birat p ∧ IsProjective (p ≫ q) ∧ SmoothN (p ≫ q) 1 := by
  have := IsProjective.isQuasiProjective q
  have := IsProjective.isProper q
  obtain ⟨D,_,p,_,_,_,_,hp,hqp,hn,U,hU,b,hb⟩ := normal_return q (𝟙 W)
  have hbir := birat_of_finite_section p hp U hU b hb
  have hdim : topologicalKrullDim D = 1 := (DML.Extension.dim_of_finite_surjective q p hp).trans hd
  have := Scheme.Hom.smooth_of_dim_le_one (p ≫ q) hdim.le (fun x => ⟨inferInstance,hn x⟩)
  refine ⟨D,inferInstance,p,inferInstance,hbir,(isProjective_iff _).mpr
    ⟨hqp,inferInstance⟩,inferInstance,?_⟩
  intro x
  exact_mod_cast ((p ≫ q).rdim_eq_dim x).trans hdim

omit [CharZero K] in
theorem finite_projective_over {π : B ⟶ Sp K} [IsProjective π] (g : T ⟶ B)
    [IsFinite g] : IsProjective (g ≫ π) := by
  have := IsProjective.isProper π
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple π
  exact (isProjective_iff _).mpr ⟨(hH.pull_affine g).isQuasiProjective _,inferInstance⟩

theorem over_generic [AlgebraicGeometry.IsIntegral B] (g : T ⟶ B) [IsFinite g] (t : T)
    (ht : g t = genericPoint B) :
    IsMax t ∧ IsDominant (incl t ≫ g) ∧ AlgebraicGeometry.Surjective (incl t ≫ g) := by
  have hmax : IsMax t := by
    intro z hz
    have he : g z ⤳ g t := Specializes.map hz g.continuous
    rw [ht] at he
    have eq : g z = g t := (he.antisymm (genericPoint_specializes _)).eq.trans ht.symm
    exact (IntegralFibers.incomparable g hz eq).le
  have : IsDominant (incl t ≫ g) :=
    ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint (locus t),by rw [Scheme.Hom.comp_apply,locus_generic,ht]⟩)⟩
  exact ⟨hmax,this,surjective_of_isDominant_of_isClosed_range _ (incl t ≫ g).isClosedMap.isClosed_range⟩

end DML.Ramification
