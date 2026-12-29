import SectionDerivativeGenerator

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem basis_of_primitive_product {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (D : R →+ M)
    (hD : ∀ a b : R, D (a*b) = a • D b + b • D a)
    (b : Module.Basis (Fin 1) R M) {q a : R}
    (hq : q ∈ maximalIdeal R) (he : D (q*a) = b 0) :
    ∃ b' : Module.Basis (Fin 1) R M, b' 0 = D q := by
  classical
  let c := b.repr (D q) 0
  have hh := congrArg (fun v : M => b.repr v 0) he
  rw [hD, map_add, map_smul, map_smul] at hh
  have hh' : q * (b.repr (D a) 0) + a*c = 1 := by
    simpa only [c, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, ite_true] using hh
  have hu : IsUnit (q * (b.repr (D a) 0) + a*c) := hh' ▸ isUnit_one
  have hn : ¬ IsUnit (q * (b.repr (D a) 0)) :=
    mem_nonunits_iff.mp (Ideal.mul_mem_right _ _ hq)
  have hac := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_left hn
  have hc : IsUnit c := (IsUnit.mul_iff.mp hac).2
  have heq : D q = c • b 0 := by
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [c]
  refine ⟨b.unitsSMul (fun _ => hc.unit),?_⟩
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, hc.unit_spec, ← heq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem section_equation_basis {X B : Scheme.{0}} (p : X ⟶ B) (h : SmoothN p 1)
    (s : B ⟶ X) (hs : s ≫ p = 𝟙 B) (y : B) (q : X.Os (s y))
    (hq : Ideal.span {q} = RingHom.ker (s.mapOs y)) :
    ∃ b : Module.Basis (Fin 1) (X.Os (s y)) ((cotangent p).stalk (s y)),
      b 0 = cotangent.dx p (s y) q := by
  obtain ⟨t,ht,b,hb⟩ := section_derivative_at p h s hs y
  have hqt : t ∈ Ideal.span {q} := by rw [hq]; exact ht
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hqt
  have hq0 : s.mapOs y q = 0 := RingHom.mem_ker.mp
    (hq ▸ (Ideal.subset_span (mem_singleton q)))
  have hqm : q ∈ maximalIdeal (X.Os (s y)) := mem_nonunits_iff.mpr (fun hu =>
    (hu.map (s.mapOs y)).ne_zero hq0)
  apply basis_of_primitive_product (cotangent.dx p (s y)) _ b hqm
    (show cotangent.dx p (s y) (q*a) = b 0 by rw [← ha, ← hb])
  intro v w
  exact Diff.dx_mul ((cotangent.family p).diff.stalk (s y)) v w

end DML.Ramification
