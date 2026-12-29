module

public import PencilBounds
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Northcott finiteness for rational functions from upper bounds outside
arbitrary finite exceptional sets of algebraic arguments. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial Set Filter Equations OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K]

def order (x : RatFunc K) : ℕ := max x.num.natDegree x.denom.natDegree

theorem finite_polynomials (n : ℕ) {S : Set K} (hs : S.Finite) :
    {P : K[X] | P.natDegree ≤ n ∧ ∀ j, P.coeff j ∈ S}.Finite := by
  let f := fun P : K[X] => fun j : Fin (n+1) => P.coeff j.val
  have hf : {v : Fin (n+1) → K | ∀ i, v i ∈ S}.Finite := Set.Finite.pi' (fun _ => hs)
  refine Set.Finite.of_finite_image (f := f) (hf.subset ?_) ?_
  · rintro _ ⟨P,hP,rfl⟩
    exact fun i => hP.2 _
  · intro P hP Q hQ h
    exact (ext_iff_natDegree_le hP.1 hQ.1).mpr (fun i hi =>
      congrFun h (⟨i,by omega⟩ : Fin (n+1)))

theorem finite_pencils {s : Set (RatFunc K)} {A : ℝ} (ho : ∀ x ∈ s, (order x : ℝ) ≤ A)
    (hb : ∀ n, ∃ S : Set K, S.Finite ∧ ∀ x ∈ s, order x = n →
      ∀ j, x.num.coeff j ∈ S ∧ x.denom.coeff j ∈ S) : s.Finite := by
  let u := fun n => {x ∈ s | order x = n}
  have hu (n) : (u n).Finite := by
    obtain ⟨S,hs,hS⟩ := hb n
    have hf := finite_polynomials n hs
    let f := fun x : RatFunc K => (x.num,x.denom)
    refine Set.Finite.of_finite_image (f := f) ((hf.prod hf).subset ?_) ?_
    · rintro _ ⟨x,⟨hx,he⟩,rfl⟩
      have h := hS x hx he
      unfold order at he
      exact ⟨⟨by change x.num.natDegree ≤ n; omega,fun j => (h j).1⟩,
        ⟨by change x.denom.natDegree ≤ n; omega,fun j => (h j).2⟩⟩
    · intro x _ y _ h
      have he : x.num = y.num ∧ x.denom = y.denom := Prod.mk.inj h
      exact x.num_div_denom.symm.trans (by rw [he.1,he.2,RatFunc.num_div_denom])
  exact ((finite_Iic ⌊A⌋₊).biUnion (t := u) (fun n _ => hu n)).subset
    (fun x hx => mem_iUnion₂.mpr ⟨order x,Nat.le_floor (ho x hx),hx,rfl⟩)

theorem northcott_ratFunc [NumberField K] {L : Type} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L] (σ : K →+* L) (A B : ℝ) (ha : 0 ≤ A) :
    {x : RatFunc K | ∀ᶠ t in cofinite, height (RatFunc.eval σ t x) ≤
      A * height t + B}.Finite := by
  have hc (x : RatFunc K) : IsCoprime (x.num.map σ) (x.denom.map σ) :=
    x.isCoprime_num_denom.map (mapRingHom σ)
  have hm (x : RatFunc K) : (x.denom.map σ).Monic := x.monic_denom.map σ
  simp only [RatFunc.eval,← eval_map]
  refine finite_pencils (A := A) ?_ ?_
  · intro x hx
    simpa only [order,natDegree_map] using pencil_degree (hc x) (hm x).ne_zero hx
  intro n
  obtain ⟨C,_,hC⟩ := pencil_coefficients n
  let w := max 1 (max A (A+B))
  refine ⟨_,finite_height (K := K) (C*w),?_⟩
  intro x hx he j
  have h := hC (hc x) (hm x) (by simpa only [order,natDegree_map] using he.symm) ha
    (le_max_left 1 (max A (A+B))) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..)) hx j
  simp only [coeff_map,height_map] at h
  exact h

end DML.Specialization
