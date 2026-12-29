module

public import GeometricFinite
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume

/-! Pullback followed by multiplication by a nonzero Jacobian-type
factor is bijective on global sections on a proper integral variety.
This uses finite dimensionality over the original ground field. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProper π]
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
include hf

theorem section_preimage (L : X.Line) (a : X.Raw) (ha : (L / f.lineMap L).Reg a)
    (hn : X.atGen a ≠ 0) (s : X.Raw) (hs : L.Reg s) :
    ∃ t, L.Reg t ∧ a * f.rawMap t = s := by
  let _ := π.spFn.toAlgebra
  let V := sections π L
  have : Module.Finite K V := finite_sections π L
  have reg (t) (ht : L.Reg t) : L.Reg (a * f.rawMap t) := by
    simpa only [div_mul_cancel] using ha.mul (ht.pull f)
  let F : X.Fn →ₗ[K] X.Fn :=
    { toFun := fun v => X.atGen a * f.mapFn v
      map_add' := fun x y => by rw [map_add,mul_add]
      map_smul' := fun c x => by
        change X.atGen a * f.mapFn (π.spFn c * x) = π.spFn c * (X.atGen a * f.mapFn x)
        rw [map_mul,← f.spFn_comp,hf,mul_left_comm] }
  have stable : ∀ x ∈ V, F x ∈ V := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,reg t ht,by rw [map_mul,f.atGen_rawMap]; rfl⟩
  have inj : Injective (F.restrict stable) := by
    intro x y e
    exact Subtype.ext (f.mapFn.injective (mul_left_cancel₀ hn (congrArg Subtype.val e)))
  obtain ⟨⟨_,t,ht,rfl⟩,he⟩ := LinearMap.surjective_of_injective inj
    (⟨X.atGen s,s,hs,rfl⟩ : V)
  refine ⟨t,ht,(reg t ht).eq_of_atGen_eq hs ?_⟩
  rw [map_mul,f.atGen_rawMap]
  exact congrArg Subtype.val he


/-- The complement of the base locus is invariant in both directions. -/
theorem factor_open (L : X.Line) (he : Eff L)
    (a : X.Raw) (ha : (L / f.lineMap L).Reg a) (hn : X.atGen a ≠ 0) :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ (∀ x, f x ∈ U ↔ x ∈ U) ∧
      ∀ x ∈ U, IsUnit (a x) := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  have sur : Function.Surjective f := range_eq_univ.mp
    (f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range)
  let U := {x : X | ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x)}
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨s,hs,hx⟩
    exact Filter.mem_of_superset ((X.unitOpen s).isOpen.mem_nhds (hs.mem_unitOpen.mpr hx))
      (fun y hy => ⟨s,hs,hs.mem_unitOpen.mp hy⟩)
  have step : ∀ x ∈ U, IsUnit (a x) ∧ f x ∈ U := by
    rintro x ⟨s,hs,hx⟩
    obtain ⟨t,ht,rfl⟩ := section_preimage π f hf L a ha hn s hs
    rw [Pi.mul_apply,Scheme.Hom.rawMap_apply,IsUnit.mul_iff,isUnit_map_iff] at hx
    exact ⟨hx.1,t,ht,hx.2⟩
  obtain ⟨s,hs,x,hx⟩ := he
  refine ⟨⟨U,op⟩,⟨x,s,hs,hx⟩,?_,fun y hy => (step y hy).1⟩
  let D := Uᶜ
  let S : Set (Closeds X) := {C | ∃ n : ℕ, (C : Set X) = (⇑f)^[n] ⁻¹' D}
  obtain ⟨C,⟨n,hn'⟩,hmin⟩ := wellFounded_lt.has_min S
    ⟨⟨D,op.isClosed_compl⟩,0,rfl⟩
  let B : Closeds X := ⟨(⇑f)^[n+1] ⁻¹' D,op.isClosed_compl.preimage (f.continuous.iterate _)⟩
  have sub : (B : Set X) ⊆ (C : Set X) := by
    rw [hn']
    intro y hy hu
    apply hy
    rw [iterate_succ_apply']
    exact (step _ hu).2
  have eq : B = C := (show B ≤ C from sub).eq_or_lt.resolve_right (hmin B ⟨n+1,rfl⟩)
  have hpre : f ⁻¹' D = D := by
    apply (sur.iterate n).preimage_injective
    rw [← preimage_comp,← Function.iterate_succ',← hn']
    exact congrArg (fun Z : Closeds X => (Z : Set X)) eq
  intro y
  exact not_iff_not.mp (Set.ext_iff.mp hpre y)

end DML
