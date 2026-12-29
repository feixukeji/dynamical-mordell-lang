module

public import UnitRigidity
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Three units on an open with thin boundary must have a monomial
relation modulo constants. This is intrinsic to the surface and its
rational orbit, without any factoriality assumption. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

theorem function_trdeg {k : Type} [Field k] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (hd : topologicalKrullDim X = 2) :
    letI := π.spFn.toAlgebra
    Algebra.trdeg k X.Fn = 2 := by
  let := π.spFn.toAlgebra
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (2 : ℕ∞) = Order.height x := by
    apply WithBot.coe_injective
    rw [WithBot.coe_ofNat]
    exact hd.symm.trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg,eq,Scheme.pt.pt_map,π.pt_ptFn_sp,
    Sp.pt_map,Sp.toRingHom_pt,RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact_mod_cast (Cardinal.toENat_eq_natCast (n := 2)).mp
    (show (Algebra.trdeg k X.Fn).toENat = ↑(2 : ℕ) from h.symm)

theorem ArithmeticCandidate.three_units (t : ArithmeticCandidate)
    {U : t.r.c.X.Opens} [AlgebraicGeometry.IsIntegral U.toScheme]
    (thin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ)
    {B : Type} [CommRing B] (v : U.toScheme ⟶ Sp B) (b : Fin 3 → Bˣ) :
    ∃ e d : Fin 3 →₀ ℕ, e ≠ d ∧ ∃ r : t.K, r ≠ 0 ∧
      v.spFn (↑(∏ i, b i ^ e i) : B) =
        (U.ι ≫ t.r.c.π).spFn r * v.spFn (↑(∏ i, b i ^ d i) : B) := by
  classical
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  have : IsDominant U.ι := Opens.isDominant_ι
    (U.isOpen.dense (Set.nonempty_coe_sort.mp (inferInstance : Nonempty U.toScheme)))
  let π := U.ι ≫ t.r.c.π
  let := π.spFn.toAlgebra
  let u := fun i => v.spFn (b i)
  have dep : ¬ AlgebraicIndependent t.K u := by
    intro h
    have tr := function_trdeg π ((dim_open t.r.c.π U.ι).trans t.r.c.dim)
    have hle := h.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin,tr] at hle
    norm_num at hle
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,he,hP⟩ := dep
  have : Nonempty P.support := Finset.nonempty_coe_sort.mpr (MvPolynomial.support_nonempty.mpr hP)
  let m (e : Fin 3 →₀ ℕ) := ∏ i, b i ^ e i
  have eq : ∑ e : P.support, π.spFn (P.coeff e.val) * v.spFn (↑(m e.val) : B) = 0 := by
    have h := congrArg (MvPolynomial.aeval u) P.as_sum
    rw [he,map_sum] at h
    simp only [MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ (fun i n => u i ^ n) (fun _ => pow_zero _)] at h
    rw [← Finset.sum_attach P.support] at h
    simp only [m,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow]
    exact h.symm
  obtain ⟨e,d,hed,r,hr⟩ := t.unit_class_relation thin v (fun e : P.support => m e.val)
    (fun e => P.coeff e.val) (fun e => MvPolynomial.mem_support_iff.mp e.property) eq
  refine ⟨e.val,d.val,fun h => hed (Subtype.ext h),r,?_,hr⟩
  intro heq
  rw [heq,map_zero,zero_mul] at hr
  exact ((m e.val).isUnit.map v.spFn).ne_zero hr

end DML
