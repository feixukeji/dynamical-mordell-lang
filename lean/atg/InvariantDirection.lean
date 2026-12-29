module

public import GradientIndependence
public import PencilIdentity
public import PrimitivePullback

/-! An invariant pencil supplies a primitive homogeneous polynomial
direction. Both the original forms and their pullbacks have zero
derivative along this direction. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}

theorem dir_mul_vector (q : Form K) (D : Fin 3 → Form K) (P : Form K) :
    dir (fun i => q * D i) P = q * dir D P := by
  simp only [dir,Finset.mul_sum,mul_assoc]

theorem dir_binary (D : Fin 3 → Form K) (P : Polynomial K) (e : ℕ)
    {A B : Form K} (ha : dir D A = 0) (hb : dir D B = 0) :
    dir D (binaryEval P e A B) = 0 := by
  have hmul {U V : Form K} (hu : dir D U = 0) (hv : dir D V = 0) :
      dir D (U*V) = 0 := by rw [dir_mul,hu,hv,mul_zero,mul_zero,zero_add]
  have hpow {U : Form K} (h : dir D U = 0) (k : ℕ) : dir D (U^k) = 0 := by
    induction k with
    | zero => rw [pow_zero,← C_1,dir_C]
    | succ k ih => rw [pow_succ]; exact hmul ih h
  unfold binaryEval
  generalize Finset.range (e+1) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,← C_0,dir_C,C_0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,dir_add,ih,add_zero]
    exact hmul (hmul (dir_C D _) (hpow ha _)) (hpow hb _)

theorem cross_kills (P Q : Form K) :
    dir (tripleCross (gradient P) (gradient Q)) P = 0 ∧
      dir (tripleCross (gradient P) (gradient Q)) Q = 0 := by
  constructor <;> simp [dir,Fin.sum_univ_three,tripleCross,gradient] <;> ring

structure Direction (T : Preserved g) where
  m : ℕ
  D : Fin 3 → Form K
  degree : ∀ i, (D i).IsHomogeneous m
  ne : D ≠ 0
  primitive : PrimitiveTriple D
  H : Form K
  hom : H.IsHomogeneous H.totalDegree
  hn : H ≠ 0
  factors : ∀ i, tripleCross (gradient T.w.A) (gradient T.w.B) i = H * D i

theorem Preserved.direction [CharZero K] (T : Preserved g) : Nonempty (Direction T) := by
  have hn := gradient_cross_ne_zero (parameter_degree_pos T.t T.w) T.w.ha T.w.hb
    T.w.ha₀ T.w.hb₀ T.reduced
  obtain ⟨m,k,D,H,_,hh,hne,hd,hD,hp,h⟩ :=
    primitive_reduction _ _ (gradient_cross_homogeneous T.w.ha T.w.hb) hn
  have hom : H.IsHomogeneous H.totalDegree := by rw [hh.totalDegree hne]; exact hh
  exact ⟨⟨m,D,hd,hD,hp,H,hom,hne,h⟩⟩

namespace Direction
variable {T : Preserved g} (v : Direction T)

theorem kills : dir v.D T.w.A = 0 ∧ dir v.D T.w.B = 0 := by
  have h := cross_kills T.w.A T.w.B
  rw [show tripleCross (gradient T.w.A) (gradient T.w.B) =
      (fun i => v.H * v.D i) from funext v.factors,dir_mul_vector,dir_mul_vector] at h
  exact ⟨(mul_eq_zero.mp h.1).resolve_left v.hn,(mul_eq_zero.mp h.2).resolve_left v.hn⟩

theorem kills_pull : dir v.D (g.subst T.w.A) = 0 ∧ dir v.D (g.subst T.w.B) = 0 := by
  have aux (p : Polynomial K) : dir v.D (C T.c * binaryEval p d T.w.A T.w.B) = 0 := by
    rw [dir_mul,dir_C,dir_binary v.D _ _ v.kills.1 v.kills.2,mul_zero,mul_zero,zero_add]
  rw [T.first,T.second]
  exact ⟨aux _,aux _⟩

end Direction

end DML.ProjectivePlane
