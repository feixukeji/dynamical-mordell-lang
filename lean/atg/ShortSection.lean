module

public import StalkCost
public import GenericAxes
public import FormField
public import PlaneHilbert

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial IsLocalRing DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
attribute [local instance] integral

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem short_section {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (p : space K) (hp : IsClosed {p}) (I : Ideal ((space K).Os p)) (b : ℕ)
    (h : 2 * Module.length ((space K).Os p) ((space K).Os p ⧸ I) < (b:ℕ∞)*b) :
    ∃ s : (space K).Raw, (hyperplane K ^ b).Reg s ∧ s ≠ 0 ∧ s p ∈ I := by
  classical
  let X := space K
  let R := X.Os p
  let _ := ((base K).spOs p).toAlgebra
  have hfin : Module.length R (R ⧸ I) ≠ ⊤ := by
    intro hh
    change 2 * Module.length R (R ⧸ I) < (b:ℕ∞)*b at h
    rw [hh] at h
    simp at h
  obtain ⟨hfd,hr⟩ := DML.Ramification.stalk_length_rank (base K) p hp I hfin
  have : FiniteDimensional K (R ⧸ I) := hfd
  obtain ⟨u,hu⟩ := Axes.exists_centered p hp
  obtain ⟨z,hz,_⟩ := Axes.stalk_coordinates hu
  let L : ↥(planeDegreeLE K b) →ₗ[K] (R ⧸ I) :=
    (I.mkQ.restrictScalars K).comp
      (((aeval z : Poly K →ₐ[K] R).toLinearMap).comp (planeDegreeLE K b).subtype)
  have hdim : Module.finrank K (R ⧸ I) < Module.finrank K ↥(planeDegreeLE K b) := by
    have hh : 2 * Module.finrank K (R ⧸ I) < b*b := by
      change 2 * Module.length R (R ⧸ I) < (b:ℕ∞)*b at h
      rw [← hr] at h
      exact_mod_cast h
    have hh' := plane_totalDegree_finrank_mul_two K b
    nlinarith
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim
  obtain ⟨P,hP,hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hdeg : P.val.totalDegree ≤ b := P.property
  have hP0' : P.val ≠ 0 := fun hh => hP0 (Subtype.ext hh)
  have hI : aeval z P.val ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hP
  let F := u.homogenize P.val b
  have hF : F.IsHomogeneous b := u.homogenize_degree _ hdeg
  have hF0 : F ≠ 0 := by
    intro hh
    apply hP0'
    rw [← u.restrict_homogenize P.val b, show u.homogenize P.val b = 0 from hh, map_zero]
  let s := PSpace.poly F
  have hs : (hyperplane K ^ b).Reg s := PSpace.reg_poly hF
  have hs0 : s ≠ 0 := by
    intro hh
    have hh' := formValue_ne hF hF0
    apply hh'
    change (space K).atGen s = 0
    rw [hh, map_zero]
  have heq (P : Poly K) : X.toFn p (aeval z P) = aeval u.coords P := by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C,aeval_C]; exact (base K).toFn_spOs p c
    | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X P i hp => rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,hp]; exact congrArg _ (hz i)
  have hval : s p = coord K u.i p ^ b * aeval z P.val := by
    apply (X.toFn_injective p)
    rw [map_mul, map_pow, heq]
    rw [((PSpace.reg_poly hF) p).toFn, ((PSpace.reg_relX (Sp K) u.i) p).toFn]
    change LineBundle.coeff ((hyperplane K)^b) p * (space K).atGen (PSpace.poly F) =
      (LineBundle.coeff (hyperplane K) p * Axes.xGen K u.i)^b * _
    rw [LineBundle.coeff_pow, show (space K).atGen (PSpace.poly F) = _ from
      Axes.lift_value hu P.val hdeg]
    ring
  exact ⟨s,hs,hs0,by rw [hval]; exact I.mul_mem_left _ hI⟩

end DML.ProjectivePlane
