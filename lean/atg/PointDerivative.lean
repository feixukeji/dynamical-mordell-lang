module

public import PointDegree
public import LogDifferential

/-! Differentiate a rational function with poles bounded by nP.
Multiplication by the canonical section of (n+1)P clears its poles.
On global sections the kernel has dimension at most one. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing Set Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume

variable {K : Type} [Field K] {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    {π : C ⟶ Sp K}

theorem regular_derivative [Smooth π]
    (d : letI := π.spFn.toAlgebra; Derivation K C.Fn C.Fn)
    (hd : ∀ (x : C) (a : C.Os x), (canonical π).Regular x (d (C.toFn x a)))
    {P : C.Line} {s : C.Raw} (hs : P.Reg s) (hn : C.atGen s ≠ 0)
    (n : ℕ) (a : C.Fn) (ha : ∀ x, (P^n).Regular x a) :
    ∀ x, (canonical π * P * P^n).Regular x
      (d (a / C.atGen s ^ n) * C.atGen s * C.atGen s ^ n) := by
  let _ := π.spFn.toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian π
  intro x
  have : IsNoetherianRing (C.Os x) := inferInstanceAs (IsNoetherianRing (C.presheaf.stalk x))
  have := normal_of_smooth π x
  apply Regular.of_dvr
  intro y _ hy
  let f := a / C.atGen s ^ n
  have hpow : C.atGen s ^ n ≠ 0 := pow_ne_zero n hn
  by_cases hu : IsUnit (s y)
  · have hi := ((hs.pow n) y).regular_inv (by rw [Pi.pow_apply]; exact hu.pow _)
    rw [map_pow] at hi
    have hr := (ha y).mul hi
    rw [mul_inv_cancel,← div_eq_mul_inv,regular_one] at hr
    obtain ⟨z,hz⟩ := hr
    have hreg := hd y z
    rw [hz] at hreg
    have ht := ((hs.pow n) y).regular
    rw [map_pow] at ht
    exact (hreg.mul (hs y).regular).mul ht
  · by_cases h0 : a = 0
    · simpa only [h0,zero_div,map_zero,zero_mul] using
        (LineBundle.reg_zero (canonical π * P * P^n) y).regular
    have hfn : f ≠ 0 := div_ne_zero h0 hpow
    have hl : (canonical π * P).Regular y (LogCurve.slope d f * C.atGen s) := by
      have hv := @LogCurve.simple_pole K C.Fn _ _ π.spFn.toAlgebra d (C.Os y)
        (C.instCommRingOs y) (Scheme.instIsDomainOs C y) hy (C.instAlgebraOsFn y)
        (Scheme.instIsFractionRingOsFn C y) ((canonical π).coeff y)
        (fun t => hd y t) (s y) (mem_nonunits_iff.mpr hu) f hfn
      rw [Regular,coeff_mul,mul_mul_mul_comm,← (hs y).toFn]
      exact hv
    have he : LogCurve.slope d f * C.atGen s * a = d f * C.atGen s * C.atGen s ^ n := by
      unfold LogCurve.slope f
      field_simp
    exact he ▸ hl.mul (ha y)

theorem constant_of_algebraic [IsAlgClosed K] {F : Type} [Field F] [Algebra K F]
    (a : F) (ha : IsAlgebraic K a) : a ∈ Set.range (algebraMap K F) := by
  have := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  have h := IntermediateField.mem_adjoin_simple_self K a
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin K {a}),IntermediateField.mem_bot] at h


theorem section_derivative [CharZero K] [IsAlgClosed K] [IsProjective π]
    (w : SmoothN π 1) {P : C.Line} {s : C.Raw} (hs : P.Reg s) (hn : C.atGen s ≠ 0)
    (n : ℕ) :
    Numerical.hd π (P^n) ≤ Numerical.hd π (canonical π * P * P^n) + 1 := by
  have := w.smooth
  have := IsProjective.isProper π
  let _ := π.spFn.toAlgebra
  obtain ⟨d,hconst,hreg⟩ := LogCurve.curve_derivation w
  let U := sections π (P^n)
  let V := sections π (canonical π * P * P^n)
  have : Module.Finite K U := finite_sections ..
  have : Module.Finite K V := finite_sections ..
  let t := C.atGen s
  have ht : t ^ n ≠ 0 := pow_ne_zero n hn
  let e : U := ⟨t^n,_,hs.pow n,map_pow ..⟩
  have he : e ≠ 0 := fun h => ht (congrArg Subtype.val h)
  let L : U →ₗ[K] V :=
    { toFun := fun a => ⟨d (a.val / t^n) * t * t^n, by
        apply regular_everywhere_iff.mp
        apply regular_derivative d hreg hs hn
        exact regular_everywhere_iff.mpr a.property⟩
      map_add' := fun a b => Subtype.ext (by
        simp only [Submodule.coe_add,add_div,map_add,add_mul])
      map_smul' := fun r a => Subtype.ext (by
        simp only [Submodule.coe_smul,smul_div_assoc,Derivation.map_smul,RingHom.id_apply,
          smul_mul_assoc]) }
  have hk : LinearMap.ker L ≤ K ∙ e := by
    intro a ha
    have hz : d (a.val / t^n) * t * t^n = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    have hzero := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ht)).resolve_right hn
    obtain ⟨r,hr⟩ := constant_of_algebraic _ (hconst _ hzero)
    apply Submodule.mem_span_singleton.mpr
    exact ⟨r,Subtype.ext ((eq_div_iff ht).mp hr)⟩
  have hker := Submodule.finrank_mono hk
  rw [finrank_span_singleton he] at hker
  have hle : finrank K U ≤ finrank K V + 1 := by
    rw [← L.finrank_range_add_finrank_ker]
    exact Nat.add_le_add (Submodule.finrank_le _) hker
  rw [hd_sections,hd_sections]
  exact_mod_cast hle

end DML.Ramification
