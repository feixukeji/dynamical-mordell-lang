module

public import UnitDimension
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.Algebra.BigOperators.Associated

/-! Algebraic parts shared with paperlib/ThreeDivisors and
paperlib/FactorialSurface, adapted to Mathlib 4.34.1. -/
@[expose] public noncomputable section
namespace DML
open PrimeSpectrum TopologicalSpace Order
variable {A ι : Type} [CommRing A] [IsDomain A] [Fintype ι]

def powerProduct (b : ι → A) (e : ι →₀ ℕ) : A := ∏ i, b i ^ e i

theorem powerProduct_ne {b : ι → A} (h : ∀ i, b i ≠ 0) (e : ι →₀ ℕ) :
    powerProduct b e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

theorem exponent_le {b : ι → A} (hp : ∀ i, Prime (b i))
    (hd : ∀ i j, i ≠ j → ¬ b i ∣ b j)
    {e d : ι →₀ ℕ} {u : A} (hu : IsUnit u)
    (eq : powerProduct b e = u * powerProduct b d) (i : ι) : e i ≤ d i := by
  classical
  by_contra! lt
  let rest (n : ι →₀ ℕ) := ∏ j ∈ Finset.univ.erase i, b j ^ n j
  have he (n : ι →₀ ℕ) : powerProduct b n = b i ^ n i * rest n :=
    (Finset.mul_prod_erase _ (fun j => b j ^ n j) (Finset.mem_univ i)).symm
  rw [he e,he d,show e i = d i + (e i - d i) by omega,pow_add,mul_assoc,
    mul_left_comm u] at eq
  have h := mul_left_cancel₀ (pow_ne_zero _ (hp i).ne_zero) eq
  have hv : b i ∣ u * rest d := by
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hr := ((hp i).dvd_or_dvd hv).resolve_left fun h => (hp i).not_isUnit (isUnit_of_dvd_unit h hu)
  exact (hp i).not_dvd_finsetProd (g := fun j => b j ^ d j)
    (fun j hj he => hd i j (Finset.mem_erase.mp hj).1.symm ((hp i).dvd_of_dvd_pow he)) hr

theorem exponents_eq {b : ι → A} (hp : ∀ i, Prime (b i))
    (hd : ∀ i j, i ≠ j → ¬ b i ∣ b j)
    {e d : ι →₀ ℕ} {u : A} (hu : IsUnit u)
    (eq : powerProduct b e = u * powerProduct b d) : e = d := by
  obtain ⟨a,rfl⟩ := hu
  have he : powerProduct b d = (↑a⁻¹ : A) * powerProduct b e := by
    rw [eq,← mul_assoc,Units.inv_mul,one_mul]
  exact Finsupp.ext fun i => le_antisymm (exponent_le hp hd a.isUnit eq i)
    (exponent_le hp hd (a⁻¹).isUnit he i)

theorem affine_curve_height (hd : topologicalKrullDim (PrimeSpectrum A) ≤ 2)
    {z : PrimeSpectrum A} (hn : z ≠ ⊥) (hc : ¬ IsClosed {z}) : z.asIdeal.height = 1 := by
  obtain ⟨m,hm,hzm⟩ := Ideal.exists_le_maximal _ z.isPrime.ne_top
  let y : PrimeSpectrum A := ⟨m,hm.isPrime⟩
  have lt : z < y := lt_of_le_of_ne hzm fun he =>
    hc (he.symm ▸ (isClosed_singleton_iff_isMaximal y).mpr hm)
  rw [topologicalKrullDim_eq_ringKrullDim] at hd
  have htop : y.asIdeal.height ≤ 2 := WithBot.coe_le_coe.mp
    (y.asIdeal.height_le_ringKrullDim_of_isPrime.trans hd)
  rw [height_eq_orderHeight] at htop ⊢
  refine le_antisymm ?_ ((le_add_self : 1 ≤ height (⊥ : PrimeSpectrum A) + 1).trans
    (height_add_one_le (bot_lt_iff_ne_bot.mpr hn)))
  by_contra! h
  have h2 : 2 ≤ height z := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
  exact (by decide : ¬(2 : ℕ∞)+1 ≤ 2)
    (((add_le_add_left h2 1).trans (height_add_one_le lt)).trans htop)

end DML
