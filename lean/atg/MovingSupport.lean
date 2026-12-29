import CriticalSquareFactor
import SectionForms
import NormalizedIdentity

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem linear_power_of_support {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : Form K} (hp : P.IsHomogeneous 1) (hP : Prime P)
    (n : ℕ) (Q : Form K) (hq : Q.IsHomogeneous n) (hQ : Q ≠ 0)
    (hz : zeroSet Q ⊆ zeroSet P) : ∃ c : K, Q = C c * P^n := by
  classical
  induction n generalizing Q with
  | zero =>
    refine ⟨Q.coeff 0,?_⟩
    simpa using homogeneous_constant hq
  | succ n ih =>
    have hd : P ∣ Q := by
      by_contra hn
      have hf := common_plane_finite P Q hp hq hP.ne_zero hQ
        (hP.irreducible.isRelPrime_iff_not_dvd.mpr hn)
      exact zeroSet_infinite (by omega : 0 < n+1) Q hq hQ
        (hf.subset (fun z h => ⟨hz h,h⟩))
    obtain ⟨R,hR⟩ := hd
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR.symm.trans_ne hQ)
    have hr := (homogeneous_factors hq hQ hR).2
    have hPdeg := hp.totalDegree hP.ne_zero
    have hrd : R.totalDegree = n := by
      have he := congrArg MvPolynomial.totalDegree hR
      rw [hq.totalDegree hQ, totalDegree_mul_of_isDomain hP.ne_zero hR0, hPdeg] at he
      omega
    have hRhom : R.IsHomogeneous n := hrd ▸ hr
    have hsub : zeroSet R ⊆ zeroSet P := by
      intro z hh
      apply hz
      change ¬ IsUnit (PSpace.poly Q z)
      rw [hR, map_mul, Pi.mul_apply]
      exact fun hu => hh (IsUnit.mul_iff.mp hu).2
    obtain ⟨c,hc⟩ := ih R hRhom hR0 hsub
    refine ⟨c,?_⟩
    rw [hR,hc,pow_succ]
    ring

end DML.ProjectivePlane
