module

public import ProjectiveEquations
public import GeometricLayer
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume

/-! Pick sufficiently many independent sections on the surface.
Their number beats the zero count on every curve of degree at most
the prescribed bound. -/
@[expose] public noncomputable section
namespace DML.Equations
open AlgebraicGeometry CategoryTheory Function Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}

def combination (π : X ⟶ Sp K) (s : Fin n → X.Raw) (c : Fin n → K) : X.Raw :=
  ∑ i, π.spCoord (c i) * s i

theorem reg_combination (π : X ⟶ Sp K) {L : X.Line} (s : Fin n → X.Raw)
    (hs : ∀ i, L.Reg (s i)) (c : Fin n → K) : L.Reg (combination π s c) := by
  classical
  suffices ∀ t : Finset (Fin n), L.Reg (∑ i ∈ t, π.spCoord (c i) * s i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact reg_zero _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact Reg.add (fun x => (hs i x).left_mul (X.regAt_𝒪.mpr (π.regAt_spCoord _ _))) ih

theorem evaluate (π : X ⟶ Sp K) (s : Fin n → X.Raw) (c : Fin n → K)
    (x : X.pt K) (hx : x.hom ≫ π = 𝟙 _) :
    x.eval (combination π s c) = ∑ i, c i * x.eval (s i) := by
  have e : π.pt x = Sp.pt (RingHom.id K) := Scheme.pt.ext (hx.trans Sp.map_id.symm)
  simp only [combination,map_sum,map_mul,π.eval_spCoord,e,Sp.toRingHom_pt,RingHom.id_apply]

theorem large_system [AlgebraicGeometry.IsIntegral X] [CharZero K]
    (π : X ⟶ Sp K) [IsProper π] (dx : topologicalKrullDim X = 2)
    {H : X.Line} (ha : H.IsAmple) (B : ℕ) :
    ∃ m : ℕ, ∃ s : Fin (m*B+2) → X.Raw,
      (∀ i, (H^m).Reg (s i)) ∧ ∀ c, c ≠ 0 → combination π s c ≠ 0 := by
  let _ := π.spFn.toAlgebra
  obtain ⟨C,hC⟩ := volume_of_big π H ha.big
  have hd : dim X = 2 := by exact_mod_cast (coe_dim π).trans dx
  obtain ⟨m,hm,hm'⟩ := (hC.and (eventually_gt_atTop (C*(B+2)))).exists
  rw [hd] at hm
  have hpos : 0 < m := by omega
  have hn : m*B+2 ≤ Volume.h0 π (H^m) := by
    by_contra! h
    have he : Volume.h0 π (H^m) ≤ m * (B+2) := by rw [Nat.mul_add]; omega
    have hh := hm.trans (Nat.mul_le_mul_left C he)
    rw [sq,mul_left_comm C] at hh
    exact hm'.not_ge (Nat.le_of_mul_le_mul_left hh hpos)
  let V := sections π (H^m)
  have : Module.Finite K V := finite_sections ..
  let e : Fin (m*B+2) ↪ Fin (Module.finrank K V) := Fin.castLEEmb hn
  let v := fun i => Module.finBasis K V (e i)
  have hv : LinearIndependent K v :=
    (Module.finBasis K V).linearIndependent.comp e e.injective
  choose s hs he using fun i => (show ∃ s, (H^m).Reg s ∧ X.atGen s = (v i).val from
    (v i).property)
  refine ⟨m,s,hs,fun c hc eq => ?_⟩
  have hsum : ∑ i, c i • v i = 0 := by
    apply Subtype.ext
    have h := congrArg X.atGen eq
    simp only [combination,map_sum,map_mul,← π.spFn_apply,he,map_zero] at h
    simp only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero]
    exact h
  exact hc (funext (Fintype.linearIndependent_iff.mp hv c hsum))

end DML.Equations
