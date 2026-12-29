module

public import WeightSpecialization
public import WeightPath
public import ResidueDirection
public import ExceptionalOrder

/-! The exceptional parameter is transcendental in the residue field.
An approximating independent pair stays independent after every
coordinate change, so the residue test applies to the final pair. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem different_weights {F : Type} [Field F] {a b : ℝ} {x y : F}
    (v : AddValuation F (WithTop ℝ)) (hx : v x = ↑a) (hy : v y = ↑b)
    (hi : Injective (wt (a,b))) : v x ≠ v y := by
  rw [hx,hy]
  intro e
  have h := WithTop.coe_inj.mp e
  have eq : wt (a,b) (Finsupp.single 0 1) = wt (a,b) (Finsupp.single 1 1) := by
    simp [wt,h]
  have hh := DFunLike.congr_fun (hi eq) 0
  simp at hh

namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem terminal_parameter [IsAlgClosed K] (ha : 0 < w.1) (hb : 0 < w.2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : ℕ → AddValuation F (WithTop ℝ)) (hv : ∀ i, Realizes K C.z (shear w m n i) (V i))
    {W : AddValuation F (WithTop ℤ)} (s : Specialization C m n W)
    {x y : F} (path : BlowPath W (C.z 0,C.z 1) (x,y))
    (hx : W x = 1) (hy : W y = 1) :
    ∀ P : Polynomial K, P ≠ 0 → W (Polynomial.aeval (x/y) P) = 0 := by
  apply residue_direction W x y V (scale w) (scale_pos ha) (fun i => (hv i).trivial) _ hx hy
  · intro r hr t ht
    obtain ⟨j,hj,he⟩ := s.law r hr
    have eq : j = t := WithTop.coe_inj.mp (hj.symm.trans ht)
    rw [← eq,← he]
    exact shear_limit ha hb hm hn V hv r hr
  · intro i
    obtain ⟨a,b,ha',hb',hi⟩ := BlowPath.real_weights W (V i) path (hv i).first
      (hv i).second (hv i).indep
    exact different_weights _ ha' hb' hi

end Chart

end DML.Eigen
