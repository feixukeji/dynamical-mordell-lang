module

public import CurveRatios
public import PrimeSlope
public import ExceptionalGram

/-! The numerical part of Proposition 8.3. Intersection, pullback
and ramification identities are inputs. The degree bound, integral
slope and growing system of forms follow from them. -/
@[expose] public noncomputable section
namespace DML.Eigen
open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace ExceptionalForm

theorem integral_dual (T U : Matrix ι ι ℤ) (hTU : T*U = 1) (hUT : U*T = 1)
    (hoff : ∀ i j, i ≠ j → gram T i j ≤ 0) (t : ι) :
    ∃ (B : ExceptionalForm ι) (Z : ι → ℤ) (β : ℕ),
      B.G = gram T ∧ B.G *ᵥ (fun i => (Z i : ℝ)) = Pi.single t 1 ∧
      0 < β ∧ Z t = (β:ℤ) ∧ (β:ℤ) = ∑ j, U t j * U t j := by
  let B : ExceptionalForm ι := ⟨gram T,gram_symm T,gram_pos T U hUT,hoff⟩
  obtain ⟨Z,hz,he⟩ := gram_inverse_column T U hTU hUT t
  have hp : 0 < Z t := by
    have h : 0 < (Z t:ℝ) := B.beta_positive hz
    exact_mod_cast h
  exact ⟨B,Z,(Z t).toNat,rfl,hz,by omega,by omega,by omega⟩

end ExceptionalForm

variable {C : Type} {deg val : C → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem canonical_bound {s : ℝ} (h : ∀ a, val a ≤ s * deg a) {d A : ℝ} (hd : 1 < d)
    (R : Finset C) (e : C → ℝ) (he : ∀ b ∈ R, 0 ≤ e b)
    (hdeg : ∑ b ∈ R, e b * deg b = 3*(d-1))
    (hjac : A + ∑ b ∈ R, e b * val b = (d-1) + d*A) :
    A+1 ≤ 3*s := by
  have hh : (∑ b ∈ R, e b * val b) ≤ ∑ b ∈ R, e b * (s * deg b) :=
    Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h b) (he b hb)
  simp_rw [mul_left_comm _ s (deg _)] at hh
  rw [← Finset.mul_sum,hdeg] at hh
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hd)).mp
  linarith

variable {B : ExceptionalForm ι} {Z : ι → ℝ} {t : ι}
    (dual : B.G *ᵥ Z = Pi.single t 1)
    (V : C → ι → ℝ) (D : C → ℝ)
    (pos : ∀ a, 0 < D a) (inc : ∀ a i, 0 ≤ (B.G *ᵥ V a) i)
    (bez : ∀ a b, a ≠ b → B.pair (V a) (V b) ≤ D a * D b)
    {s : ℝ} (hs : 0 < s) (hb : s^2 = Z t)

include dual pos inc bez hs hb

theorem series_of_intersections {K F : Type} [Field K] [Field F] [Algebra K F]
    {W : AddValuation F (WithTop ℤ)} {z : Fin 2 → F} {β A : ℕ}
    (cluster : Cluster K W z β A) (triv : ∀ c : K, c ≠ 0 → W (algebraMap K F c) = 0)
    (hβ : Z t = β) {d : ℝ} (hd : 1 < d)
    (pull : ∀ a, ∃ (S : Finset C) (e : C → ℝ), (∀ b ∈ S, 0 < e b) ∧
      (∃ b ∈ S, a ≠ b) ∧ (∑ b ∈ S, e b * D b = d * D a) ∧
      (∑ b ∈ S, e b * V b t = d * V a t))
    (R : Finset C) (e : C → ℝ) (he : ∀ b ∈ R, 0 ≤ e b)
    (hdeg : ∑ b ∈ R, e b * D b = 3*(d-1))
    (hjac : (A:ℝ) + ∑ b ∈ R, e b * V b t = (d-1) + d*A)
    (orders : ∀ P : Poly K, Prime P → ∃ (a : C) (j : ℤ),
      W (MvPolynomial.aeval z P) = ↑j ∧ (j:ℝ) = V a t ∧ D a = P.totalDegree) :
    (∀ a, V a t ≤ s * D a) ∧ (A:ℝ)+1 ≤ 3*s ∧
    ∃ n : ℕ, 0 < n ∧ s = n ∧ ∀ m : ℕ, HasSeries K z W (2*m*n) (2*m*β) (m+1) := by
  have h (a) : V a t ≤ s * D a := by
    obtain ⟨S,k,hk,hn,h₁,h₂⟩ := pull a
    exact curve_bound dual V D pos inc bez hs hb a S k d hk hn h₁ h₂
  have ha := canonical_bound (val := fun a => V a t) h hd R e he hdeg hjac
  refine ⟨h,ha,cluster.series triv hs (hb.trans hβ) (slope_of_prime hs triv ?_) ha⟩
  intro P hP
  obtain ⟨a,j,hj,hv,hD⟩ := orders P hP
  exact ⟨j,hj,by rw [hv,← hD]; exact h a⟩

end DML.Eigen
