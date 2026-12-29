import BoundaryFrame
import TransverseChange

/-! The polynomial on the quotient changes by a scalar conjugacy.
In particular the critical orbit condition is intrinsic. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}

theorem fixed_raw_value {X : Scheme.{0}} (g : X ⟶ X) {z : X} (hz : g z = z)
    (s : X.Raw) : fixedStalk g hz (s z) = g.rawMap s z := by
  have aux (q : X) (hq : g z = q) : g.mapOs' z q hq (s q) = g.rawMap s z := by
    subst q
    rw [Scheme.Hom.mapOs'_rfl,Scheme.Hom.rawMap_apply]
  exact aux z hz

omit [CharZero K] in
theorem fixed_residue (hf : f ≫ base K = base K) (hc : IsClosed {p}) (hfix : f p = p)
    (σ : (space K).Os p →+* K) [IsLocalHom σ] (hσ : ∀ k, σ ((base K).spOs p k) = k)
    (x : (space K).Os p) : σ (fixedStalk f hfix x) = σ x := by
  have h : σ.comp (fixedStalk f hfix) = σ := by
    apply residue_unique (base K) _ hc _ _ _ hσ
    intro k
    rw [RingHom.comp_apply,Scheme.Hom.spOs_apply,fixed_raw_value]
    have hh := Scheme.Hom.comp_spCoord f (base K) k
    rw [hf] at hh
    rw [← hh]
    exact hσ k
  exact DFunLike.congr_fun h x

theorem BoundaryFrame.scaling (hf : f ≫ base K = base K) (hd : 1 < d)
    (hc : IsClosed {p}) (hfix : f p = p)
    (B C : BoundaryFrame f l p d) : ∃ L A : K, L ≠ 0 ∧ A ≠ 0 ∧
      C.σ C.u * L^d = L*B.σ B.u ∧ C.σ C.a * A^d = A*B.σ B.a ∧
      L*C.σ C.b = A*B.σ B.b := by
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  obtain ⟨hs,hn,L,A,D,hL,hA,hx,hy⟩ := transverse_change hc l B.m C.m B.different C.different
    B.onLine B.cross C.cross B.regS C.regS B.regT C.regT B.eqS C.eqS B.eqT C.eqT
  have hs0 : B.σ (B.s p) = 0 := not_ne_iff.mp fun h =>
    (B.eqS p).mpr B.onLine (IsUnit.of_map _ _ (isUnit_iff_ne_zero.mpr h))
  have ht0 : B.σ (B.t p) = 0 := not_ne_iff.mp fun h =>
    (B.eqT p).mpr B.cross (IsUnit.of_map _ _ (isUnit_iff_ne_zero.mpr h))
  obtain ⟨h₁,h₂,h₃⟩ := transverse_coefficients (fixedStalk f hfix) B.σ
    (fixed_residue hf hc hfix B.σ B.coeff) hd hs hn hs0 ht0 hx hy
    ((fixed_raw_value f hfix B.s).trans B.pullS) ((fixed_raw_value f hfix C.s).trans C.pullS)
    ((fixed_raw_value f hfix B.t).trans B.pullT) ((fixed_raw_value f hfix C.t).trans C.pullT)
  rw [residue_unique (base K) _ hc C.σ B.σ C.coeff B.coeff]
  exact ⟨_,_,(hL.map B.σ).ne_zero,(hA.map B.σ).ne_zero,h₁,h₂,h₃⟩

theorem BoundaryFrame.periodic_iff (hf : f ≫ base K = base K) (hd : 1 < d)
    (hc : IsClosed {p}) (hfix : f p = p)
    (B C : BoundaryFrame f l p d) : C.periodic ↔ B.periodic := by
  obtain ⟨L,A,hL,hA,h₁,h₂,h₃⟩ := B.scaling hf hd hc hfix C
  exact zeroCycle_scale hL hA (B.unitU.map B.σ).ne_zero (C.unitU.map C.σ).ne_zero h₁ h₂ h₃

theorem BoundaryFrame.test (hf : f ≫ base K = base K) (hd : 1 < d)
    (hc : IsClosed {p}) (hfix : f p = p)
    (B : BoundaryFrame f l p d) : PeriodicBoundary f l p d ↔ B.periodic := by
  constructor
  · rintro ⟨C,hC⟩
    exact (B.periodic_iff hf hd hc hfix C).mp hC
  exact fun h => ⟨B,h⟩

end DML.ProjectivePlane
