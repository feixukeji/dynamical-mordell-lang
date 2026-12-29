module

public import SaturatedField
public import SeriesIndependent
public import CanonicalEstimate

/-! The slope-saturating linear series produces a nonconstant field
of rational functions stable under the endomorphism. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {z : Fin 2 → F} {s k : ℕ} {φ : F →ₐ[K] F} {d : ℕ}
    (hb : SlopeBound K z V (s:ℝ)) (triv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)

namespace Ratio

include triv in
theorem field_stable (g : PlaneExpression z V φ d) (he : ∀ r, V (φ r) = d • V r) :
    ∀ x ∈ ratioField z s triv, φ x ∈ ratioField z s triv :=
  fun _ hx => Ratio.pull hx g he

include triv hb in
theorem field_trivial :
    ∀ x ∈ ratioField z s triv, x ≠ 0 → V x = 0 := fun _ hx => Ratio.trivial hb hx

include triv hb in
theorem nonconstant (hs : HasSeries K z V k (s*k) 2) : ratioField z s triv ≠ ⊥ := by
  have hi : Injective (aeval z : Poly K →ₐ[K] F) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun P h => of_not_not fun hn => aeval_ne_zero_of_slopeBound hb hn h
  obtain ⟨P,Q,hp,hq,hvp,hvq,hne,hn⟩ := series_not_constant hs hi
  have mem : aeval z P / aeval z Q ∈ ratioField z s triv :=
    (show Ratio K z V s _ from ⟨k,P,Q,⟨hp,hvp⟩,⟨hq,hvq⟩,
      aeval_ne_zero_of_slopeBound hb hne,rfl⟩)
  exact fun e => hn (e ▸ mem)

end Ratio

variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)
    (hd : 1 < d)
    (he : ∀ q, V (φ q) = d • V q)
    (g : PlaneExpression ![a,b] V φ d)

include E S hd he g in
theorem invariant_ratio_field [CharZero K] {s : ℝ} (hs : 0 < s) (hsq : s^2 = β)
    (bound : SlopeBound K ![a,b] V s) :
    ∃ n : ℕ, 0 < n ∧ s = n ∧
      ratioField ![a,b] n E.trivial ≠ ⊥ ∧
      (∀ r ∈ ratioField ![a,b] n E.trivial, r ≠ 0 → V r = 0) ∧
      ∀ r ∈ ratioField ![a,b] n E.trivial, φ r ∈ ratioField ![a,b] n E.trivial := by
  obtain ⟨n,hn,hns,hh⟩ := tower_series E S hd he g hs hsq bound
  subst s
  have eq : β = n*n := by rw [pow_two] at hsq; exact_mod_cast hsq.symm
  have hw := hh 1
  rw [show 2 * 1 * β = n * (2 * 1 * n) by rw [eq]; ring] at hw
  exact ⟨n,hn,rfl,Ratio.nonconstant bound E.trivial hw,Ratio.field_trivial bound E.trivial,
    Ratio.field_stable E.trivial g he⟩

end DML.Eigen
