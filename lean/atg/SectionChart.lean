module
public import PlaneGeometry
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
theorem section_chart {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin 3) (d : ℕ) (s : (space K).Raw) (hs : (hyperplane K ^ d).Reg s) :
    ∃ k : ℕ, ∃ P : MvPolynomial (Fin 3) K,
      P.IsHomogeneous (d+k) ∧ PSpace.poly P = (PSpace.relX (Sp K) i)^k * s := by
  classical
  have := integral K
  let T := space K
  let H := hyperplane K
  let u := PSpace.relX (Sp K) i
  let U : T.Opens := PSpace.relChart (Sp K) i
  let g : T.Fn := T.atGen s / (T.atGen u)^d
  have hreg (x : T) (hx : x ∈ U) : (1 : T.Line).Regular x g := by
    have hu : IsUnit (u x) := (PSpace.isUnit_relX _ _ _).mpr hx
    have hh := (hs x).regular.mul
      (((PSpace.reg_relX (Sp K) i).pow d x).regular_inv (by
        change IsUnit (u x ^ d)
        exact hu.pow _))
    rw [mul_inv_cancel] at hh
    simpa only [g, div_eq_mul_inv, map_pow] using hh
  let w := (1 : T.Line).extendFn g
  have hw : T.RegOn U w := by
    intro x hx
    apply T.regAt_𝒪.mp
    apply LineBundle.one_regAt.mp
    exact (hreg x hx).regAt_extendFn
  have hwg : T.atGen w = g := LineBundle.atGen_extendFn _ _
  have hne : (U : Set T).Nonempty := by
    let v := PSpace.ofAffine (Sp K) i
    let a : ↥(𝔸({j // j ≠ i}; Sp K)) := Classical.ofNonempty
    refine ⟨v a, ?_⟩
    change v a ∈ PSpace.relChart (Sp K) i
    rw [← PSpace.opensRange_ofAffine]
    exact ⟨a,rfl⟩
  have hη : genericPoint T ∈ U := by
    obtain ⟨x,hx⟩ := hne
    exact (genericPoint_specializes x).mem_open U.isOpen hx
  have huη : IsUnit (u (genericPoint T)) := (PSpace.isUnit_relX _ _ _).mpr hη
  have hu0 : T.atGen u ≠ 0 := by
    rw [T.atGen_apply]
    exact huη.ne_zero
  obtain ⟨m, ⟨P,hP,hPw⟩, hm⟩ :=
    ((PSpace.eventually_exists_chartPoly i hw.sectionOf).and (eventually_ge_atTop d)).exists
  let k := m - d
  have hm' : d+k = m := by dsimp [k]; omega
  have heη : PSpace.poly P (genericPoint T) =
      u (genericPoint T)^m * w (genericPoint T) := by
    rw [PSpace.poly_eq i hP _ hη, hPw, Scheme.RegOn.germOs_sectionOf]
  have hegen : T.atGen (PSpace.poly P) = (T.atGen u)^m * g := by
    rw [← hwg]
    change PSpace.poly P (genericPoint T) = u (genericPoint T)^m * w (genericPoint T)
    exact heη
  have hreg' : (H^(d+k)).Reg (u^k*s) := by
    rw [pow_add, mul_comm (H^d)]
    exact ((PSpace.reg_relX (Sp K) i).pow k).mul hs
  have heq : T.atGen (PSpace.poly P) = T.atGen (u^k*s) := by
    rw [hegen, ← hm', pow_add, map_mul, map_pow]
    dsimp only [g]
    field_simp
  refine ⟨k,P,hm' ▸ hP,?_⟩
  have hpreg : (H^(d+k)).Reg (PSpace.poly P) := by
    rw [hm']
    exact PSpace.reg_poly hP
  exact hpreg.eq_of_atGen_eq hreg' heq

end DML.ProjectivePlane
