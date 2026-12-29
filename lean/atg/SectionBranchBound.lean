module
public import MarkedModel
public import WanderingPrime

@[expose] public noncomputable section
namespace DML.Ramification.NormalizedChain
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem branch_section_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K}
    [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2) {f : X ⟶ X}
    (c : NormalizedChain π f) {H : X.Line} {b : ℕ} {s : X.Raw}
    (hs : (H^b).Reg s) (hn : s ≠ 0) :
    ∀ᶠ i in atTop, ∀ z : c.E i,
      (vanishing ((c.ν i).rawMap s) z).toNat ≤ b * (c.deg H i).toNat ∧
        vanishing ((c.ν i).rawMap s) z ≠ ⊤ := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFiniteType π := inferInstance
  let U : Set X := ((X.unitOpen s : X.Opens) : Set X)ᶜ
  have hU : IsClosed U := (X.unitOpen s).isOpen.isClosed_compl
  have hgen : genericPoint X ∉ U := fun h => h (hs.mem_unitOpen.mpr (gen_unit_of_ne hs hn))
  have hfin := finite_primes_in π dim hU hgen
  have hi : {i : ℕ | ¬ IsUnit (s (c.x i))}.Finite := by
    apply Set.Finite.subset (hfin.preimage (c.distinct.injOn))
    intro i hi
    exact ⟨(not_congr hs.mem_unitOpen).mpr hi, c.prime i⟩
  have hev : ∀ᶠ i in atTop, IsUnit (s (c.x i)) := by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact hi
  filter_upwards [hev] with i hi
  let C := c.E i
  have := (c.curves i).integral
  have := (c.curves i).projective
  have hdim : topologicalKrullDim (c.E i) = 1 := dim_curve (c.curves i).smooth
  let t := (c.ν i).rawMap s
  have ht : t ≠ 0 := by
    have hu : IsUnit (t (genericPoint (c.E i))) := by
      apply ((c.ν i).isUnit_rawMap s _).mpr
      change IsUnit (s ((c.curves i).map (genericPoint _)))
      rwa [(c.curves i).generic]
    exact fun h => hu.ne_zero (congrFun h _)
  have hreg := hs.pull (c.ν i)
  have hf := finiteZeros (c.base i) hdim.le hreg ht
  have hdeg := degree_eq_zeros (c.base i) hdim hreg ht
  rw [map_pow, Numeric.power_degree (c.base i) hdim] at hdeg
  intro z
  refine ⟨?_, (hf.length z).ne⟩
  have hle : (vanishing t z).toNat ≤ zeros t := by
    change _ ≤ ∑ᶠ w : c.E i, (vanishing t w).toNat
    apply single_le_finsum z
    · apply hf.finite.subset
      intro w hw
      change (vanishing t w).toNat ≠ 0 at hw
      change vanishing t w ≠ 0
      intro he
      apply hw
      rw [he]
      rfl
    · intro w
      exact Nat.zero_le _
  have heq : (zeros t : ℤ) = b * c.deg H i := hdeg.symm
  have heq' : zeros t = b * (c.deg H i).toNat := by
    by_cases hb : b = 0
    · simp [hb] at heq ⊢
      exact_mod_cast heq
    have hb' : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    have hd : 0 ≤ c.deg H i := by
      have : (0 : ℤ) ≤ (zeros t : ℤ) := by positivity
      rw [heq] at this
      exact nonneg_of_mul_nonneg_right this hb'
    have hh : (zeros t : ℤ) = (b : ℤ) * ((c.deg H i).toNat : ℤ) := by
      rwa [Int.toNat_of_nonneg hd]
    exact_mod_cast hh
  exact hle.trans_eq heq'

end DML.Ramification.NormalizedChain
