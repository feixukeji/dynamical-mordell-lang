module

public import SegreForms
public import RankOneFactors
public import BinaryRoot

/-! Each diagonal entry of a base-free rank-one matrix with
equal off-diagonal entries along the diagonal must be nonzero. -/
@[expose] public noncomputable section
namespace DML.Segre
open MvPolynomial

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem diagonal_zero {A : Quad K} {d : ℕ} (hd : 0 < d) (ha : Bi A d d) :
    ∃ x : V2 K, x ≠ 0 ∧ ev x x A = 0 := by
  let f : Ix → Fin 2 := Sum.elim id id
  have he (x : V2 K) : MvPolynomial.eval x (rename f A) = ev x x A := by
    have h : (MvPolynomial.eval x).comp (rename f : Quad K →ₐ[K] _).toRingHom =
        ev x x := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev]
      · intro i; cases i <;> simp [ev,f]
    exact DFunLike.congr_fun h A
  obtain ⟨x,hx,h⟩ := binary_root (Nat.add_pos_left hd d) (rename f A) (by
    intro x t
    rw [he,he,ha,pow_add])
  exact ⟨x,hx,by rwa [← he]⟩

def Free (A B : Quad K) : Prop :=
  ∀ x y : V2 K, x ≠ 0 → y ≠ 0 → ev x y A ≠ 0 ∨ ev x y B ≠ 0

theorem factor_cover {d : ℕ} (hd : 0 < d) (A B C D : Quad K)
    (ha : Bi A d d) (hd' : Bi D d d) (he : A*D = B*C)
    (hn : ∀ x y : V2 K, x ≠ 0 → y ≠ 0 →
      ev x y A ≠ 0 ∨ ev x y B ≠ 0 ∨ ev x y C ≠ 0 ∨ ev x y D ≠ 0)
    (h : ∀ x y : V2 K, ev x y B - ev x y C = (x 0*y 1-x 1*y 0)^d) :
    ∃ a b c e : Quad K, A = a*c ∧ B = a*e ∧ C = b*c ∧ D = b*e ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ e ≠ 0 ∧ Free a b ∧ Free c e := by
  have diag (x : V2 K) (hx : x ≠ 0) (hA : ev x x A = 0) (hD : ev x x D = 0) :
      False := by
    have eq := h x x
    rw [mul_comm (x 0),sub_self,zero_pow hd.ne'] at eq
    have he' := congrArg (ev x x) he
    rw [map_mul,map_mul,hA,zero_mul,sub_eq_zero.mp eq] at he'
    have hc := mul_self_eq_zero.mp he'.symm
    have hb := (sub_eq_zero.mp eq).trans hc
    simpa [hA,hD,hb,hc] using hn x x hx hx
  have hA : A ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hD⟩ := diagonal_zero hd hd'
    exact diag x hx (by rw [hz,map_zero]) hD
  have hD : D ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hA'⟩ := diagonal_zero hd ha
    exact diag x hx hA' (by rw [hz,map_zero])
  obtain ⟨a,b,c,e,rfl,rfl,rfl,rfl⟩ := DML.ProjectivePlane.rank_one_factors A B C D he
  refine ⟨a,b,c,e,rfl,rfl,rfl,rfl,left_ne_zero_of_mul hA,left_ne_zero_of_mul hD,
    right_ne_zero_of_mul hA,right_ne_zero_of_mul hD,?_,?_⟩
  · intro x y hx hy
    by_contra! hz
    simpa [hz.1,hz.2] using hn x y hx hy
  · intro x y hx hy
    by_contra! hz
    simpa [hz.1,hz.2] using hn x y hx hy

end DML.Segre
