module

public import CurveTuple

/-! A tuple over the generic point determines a smooth splitting
curve. Its coordinate projections are finite and dominant. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

variable {X T A B D : Scheme.{0}}

theorem dominant_factor [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral D] (u : D ⟶ A) (f : A ⟶ B)
    [IsFinite f] [IsDominant f] (g : D ⟶ B) [IsDominant g] (he : u ≫ f = g) :
    IsDominant u := by
  have h : f (genericPoint A) = f (u (genericPoint D)) := by
    rw [← Scheme.Hom.comp_apply,he,g.genericPoint_map,f.genericPoint_map]
  have hx := IntegralFibers.incomparable f (genericPoint_specializes _) h
  exact ⟨fun x => (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure ⟨genericPoint D,hx.symm⟩)⟩

theorem tuple_distinct [X.IsSeparated] [AlgebraicGeometry.IsIntegral D]
    (t : T) (p : D ⟶ locus t) [IsDominant p] {Ω : Type} [Field Ω]
    (z : Sp Ω ⟶ T) (hz : ∀ x, z x = t)
    {r : ℕ} (v : Fin r → (T ⟶ X)) (hi : Function.Injective (fun i => z ≫ v i)) :
    Function.Injective (fun i => (p ≫ incl t) ≫ v i) := by
  obtain ⟨y,hy⟩ := lift_field_point z (TopologicalSpace.Closeds.closure {t}) (by
    rintro _ ⟨x,rfl⟩
    exact subset_closure (hz x))
  change y ≫ incl t = z at hy
  intro i j e
  have h : incl t ≫ v i = incl t ≫ v j := by
    apply ext_of_isDominant p
    simpa only [Category.assoc] using e
  apply hi
  simp only [← hy,Category.assoc,h]

structure SplitFamily (f : A ⟶ B) (g : D ⟶ B) {r : ℕ} (u : Fin r → (D ⟶ A)) : Prop where
  common : ∀ i, u i ≫ f = g
  finite : ∀ i, IsFinite (u i)
  dominant : ∀ i, IsDominant (u i)
  etale : ∀ t, (∀ i, f.EtaleAt (u i t)) → g.EtaleAt t

variable {K : Type} [Field K] [CharZero K] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral A] [X.IsSeparated]

theorem exists_splitting {π : B ⟶ Sp K} [IsProjective π] (hb : SmoothN π 1)
    (f : A ⟶ B) [IsFinite f] [IsDominant f] (last : A ⟶ X)
    {Ω : Type} [Field Ω] (b : Sp Ω ⟶ B) (hgen : ∀ w, b w = genericPoint B)
    {r : ℕ} (a : Fin r → (Sp Ω ⟶ A)) (ha : ∀ i, a i ≫ f = b)
    (hi : Function.Injective (fun i => a i ≫ last)) :
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (g : D ⟶ B)
      (u : Fin r → (D ⟶ A)), IsFinite g ∧ IsDominant g ∧ IsProjective (g ≫ π) ∧
      SmoothN (g ≫ π) 1 ∧ SplitFamily f g u ∧ Function.Injective (fun i => u i ≫ last) := by
  have := hb.smooth
  have := IsProjective.isProper π
  obtain ⟨T,h,v,z,_,hv,he,hz,het⟩ := tuple_product f b a ha
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (h ≫ π)
  let w : Sp Ω := Classical.ofNonempty
  let t := z w
  have ht : h t = genericPoint B := by
    unfold t
    rw [← Scheme.Hom.comp_apply,he,hgen]
  obtain ⟨hmax,_,_⟩ := over_generic h t ht
  have := finite_projective_over (π := π) (incl t ≫ h)
  have hd := (Extension.dim_of_finite_surjective π (incl t ≫ h) (incl t ≫ h).surjective).trans
    (dim_curve hb)
  obtain ⟨D,_,p,_,hp,hpr,hsm⟩ := normalize_curve ((incl t ≫ h) ≫ π) hd
  have := hp.isDominant
  let g := p ≫ incl t ≫ h
  let u (i) := (p ≫ incl t) ≫ v i
  have hcomm (i) : u i ≫ f = g := by unfold u g; rw [Category.assoc,hv,Category.assoc]
  have e : p ≫ (incl t ≫ h) ≫ π = g ≫ π := by unfold g; simp only [Category.assoc]
  rw [e] at hpr hsm
  refine ⟨D,inferInstance,g,u,inferInstance,inferInstance,hpr,hsm,
    ⟨hcomm,?_,fun i => dominant_factor _ f g (hcomm i),?_⟩,?_⟩
  · intro i
    have : IsFinite (u i ≫ f) := by rw [hcomm]; infer_instance
    exact IsFinite.of_comp _ f
  · intro d h
    exact etale_normalized π _ hmax p hp d (het _ h)
  · have h' := tuple_distinct t p z (fun z' => congrArg z (Subsingleton.elim z' w))
      (fun i => v i ≫ last) (by
        intro i j eq
        apply hi
        simpa only [← Category.assoc,hz] using eq)
    exact fun i j eq => h' (by simpa only [u,Category.assoc] using eq)

end DML.Ramification
