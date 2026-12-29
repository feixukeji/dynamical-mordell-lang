module

public import LocalRoot

/-! Local boundedness is preserved by integral dependence. The constant
is independent of the point, the local subring, and the specialization. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open Set Polynomial OAI.NumberTheory.Transcendence.Arith

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L)
    {F : Type} [Field F] [Algebra K F] {n : ℕ}

theorem controlled_integral {z : Fin n → F} {x : F}
    (hx : IsIntegral (Algebra.adjoin K (range z)) x) : g.Controlled z x := by
  obtain ⟨P,hP,hx⟩ := hx
  let d := P.natDegree
  let a : Fin (d+1) → F := fun j => (P.coeff j.val).val
  have ha (j) : a j ∈ Algebra.adjoin K (range z) := (P.coeff j.val).property
  choose C hC h using fun j => g.controlled_ring (ha j)
  refine ⟨Real.log 2 + ∑ j, C j,add_nonneg (Real.log_nonneg (by norm_num))
    (Finset.sum_nonneg fun j _ => hC j),?_⟩
  intro R φ hR hφ hr
  let b : Fin (d+1) → R := fun j => ⟨a j,hR _ (ha j)⟩
  let y : R := ⟨x,hr⟩
  have hl : b (Fin.last d) = 1 := by
    apply Subtype.ext
    change (P.coeff P.natDegree).val = 1
    rw [hP.coeff_natDegree]
    rfl
  have he : ∑ j, b j * y^j.val = 0 := by
    apply Subtype.ext
    change R.subtype (∑ j, b j * y^j.val) = R.subtype 0
    simp only [map_sum,map_mul,map_pow,map_zero]
    rw [eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hx
    exact hx
  apply g.local_root (a := φ ∘ b) (C := C)
  · rw [Function.comp_apply,hl,map_one]
  · simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply] using congrArg φ he
  · exact fun j => h j R φ hR hφ (hR _ (ha j))

end DML.Specialization.Geometric
