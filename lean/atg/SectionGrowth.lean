module

public import NumericFiniteness
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume

/-! A lower bound for the number of sections after pullback,
with a fixed twist to clear the denominators of a finite family
of independent rational functions. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical OAI.NumberTheory.Vojta.Geometry.Volume

variable {k : Type} [Field k] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem hd_sections (π : X ⟶ Sp k) (L : X.Line) :
    letI := π.spFn.toAlgebra
    hd π L = (Module.finrank k (sections π L) : ℤ) := by
  let _ := π.spFn.toAlgebra
  let e : S π L.toMod →ₗ[k] ↥(sections π L) :=
    { toFun := fun s => ⟨_,_,L.reg_sections s,rfl⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hi : Function.Injective e := by
    intro s t h
    have he := LineBundle.Reg.eq_of_atGen_eq (L.reg_sections s) (L.reg_sections t) (congrArg Subtype.val h)
    have ext' (a b : L.toMod.Sections) (eq : ∀ x, a.app x () = b.app x ()) : a = b := by
      ext x
      exact eq x
    exact ext' s t (congrFun he)
  have hs : Function.Surjective e := by
    rintro ⟨_,s,hs,rfl⟩
    exact ⟨L.sectionOfReg s hs,rfl⟩
  exact congrArg Int.ofNat (LinearEquiv.ofBijective e ⟨hi,hs⟩).finrank_eq

variable (π : Y ⟶ Sp k) (f : X ⟶ Y) [IsDominant f]

theorem section_growth [CharZero k] [IsProjective (f ≫ π)] [IsProjective π]
    {M : X.Line} {r : ℕ} (v : Fin r → X.Fn)
    (hi : ∀ c : Fin r → Y.Fn, ∑ i, v i * f.mapFn (c i) = 0 → ∀ i, c i = 0)
    (s : X.Raw) (hn : X.atGen s ≠ 0)
    (ht : ∀ i, ∃ t, M.Reg t ∧ X.atGen t = v i * X.atGen s)
    (L : Y.Line) : (r : ℤ) * hd π L ≤ hd (f ≫ π) (M * f.lineMap L) := by
  let _ := π.spFn.toAlgebra
  let _ := (f ≫ π).spFn.toAlgebra
  let U := sections π L
  let V := sections (f ≫ π) (M * f.lineMap L)
  have := IsProjective.isProper (f ≫ π)
  have := IsProjective.isProper π
  have : Module.Finite k U := finite_sections ..
  have : Module.Finite k V := finite_sections ..
  let g : (Fin r → U) →ₗ[k] ↥V :=
    { toFun := fun c => ⟨∑ i, v i * X.atGen s * f.mapFn (c i).val, by
        apply V.sum_mem
        intro i _
        obtain ⟨t,hreg,he⟩ := ht i
        obtain ⟨b,hb,eq⟩ := (c i).property
        exact ⟨_,hreg.mul (hb.pull f),by rw [map_mul,he,f.atGen_rawMap,eq]⟩⟩
      map_add' := fun a b => Subtype.ext (by
        simp only [Pi.add_apply,Submodule.coe_add,map_add,mul_add,Finset.sum_add_distrib])
      map_smul' := fun a c => Subtype.ext (by
        simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change _ * f.mapFn (π.spFn a * (c i).val) = (f ≫ π).spFn a * _
        rw [map_mul,f.spFn_comp,mul_left_comm]) }
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have e : ∑ i, v i * X.atGen s * f.mapFn (c i).val = 0 := congrArg Subtype.val hc
    simp only [mul_right_comm (a := _) (b := X.atGen s),← Finset.sum_mul] at e
    exact funext fun i => Subtype.ext (hi _ ((mul_eq_zero.mp e).resolve_right hn) i)
  have h := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at h
  rw [hd_sections,hd_sections,← Nat.cast_mul]
  exact_mod_cast h

end DML.Ramification
