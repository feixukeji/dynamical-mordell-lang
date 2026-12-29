module

public import HilbertSteps

/-! Restrict the prime curve to a hyperplane missing its generic
point. The restriction is Cartier even if the hyperplane section
is reducible or nonreduced. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem regular_mod {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    (g : R →+* S) (hg : Function.Surjective g) (s t : R) (hs : s ≠ 0)
    (ht : RingHom.ker g = Ideal.span {t})
    (cop : ∀ a, s ∣ t * a → s ∣ a) : IsRegular (g s) := by
  have aux : ∀ b, g s * b = 0 → b = 0 := by
    intro b
    obtain ⟨x,rfl⟩ := hg b
    rw [← map_mul]
    intro e
    have h : s*x ∈ RingHom.ker g := e
    rw [ht,Ideal.mem_span_singleton] at h
    obtain ⟨a,ha⟩ := h
    obtain ⟨z,hz⟩ := cop a ⟨x,ha.symm⟩
    rw [hz,mul_left_comm] at ha
    have h' : x ∈ RingHom.ker g := by
      rw [ht,Ideal.mem_span_singleton]
      exact ⟨z,mul_left_cancel₀ hs ha⟩
    exact h'
  rw [isRegular_iff_mem_nonZeroDivisors,mem_nonZeroDivisors_iff]
  exact ⟨aux,fun b h => aux b ((mul_comm ..).trans h)⟩

variable {X C D : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral C] {i : D ⟶ X} [IsClosedImmersion i]
    {j : C ⟶ X} [IsClosedImmersion j] {A B : X.Line} {s t : X.Raw}

theorem transversal_cut (hc : Cut j B s) (ht : Cut i A t)
    (hn : j.rawMap t ≠ 0) (y : D) : IsRegular (i.rawMap s y) := by
  have cop (x : X) (a : X.Os x) (hd : s x ∣ t x * a) : s x ∣ a := by
    by_cases hx : x ∈ range j
    · obtain ⟨z,rfl⟩ := hx
      have hker : RingHom.ker (j.mapOs z) = Ideal.span {s (j z)} :=
        (j.stalk_ker z).symm.trans (hc.stalk _)
      rw [← Ideal.mem_span_singleton,← hker,RingHom.mem_ker] at hd ⊢
      rw [map_mul] at hd
      exact (mul_eq_zero.mp hd).resolve_left
        ((reg_ne_zero_iff (ht.reg.pull j) z).mp hn)
    · exact ((hc.unit_iff x).mpr hx).dvd
  exact regular_mod (i.mapOs y) (SurjectiveOnStalks.stalkMap_surjective i y)
    (s (i y)) (t (i y)) ((hc.regular _).ne_zero)
    ((i.stalk_ker y).symm.trans (ht.stalk _)) (cop _)

theorem hyperplane_dimension {K : Type} [Field K] (π : X ⟶ Sp K)
    [LocallyOfFiniteType π] (dim : topologicalKrullDim X = 2)
    (ht : Cut i A t) (ht' : t ≠ 0) : topologicalKrullDim D ≤ 1 := by
  have ng : genericPoint X ∉ range i :=
    (ht.unit_iff _).mp (gen_unit_of_ne ht.reg ht')
  rw [Scheme.topologicalKrullDim_eq,krullDim_eq_iSup_height]
  apply iSup_le
  intro y
  have hlt : i y < genericPoint X :=
    lt_iff_le_not_ge.mpr ⟨genericPoint_specializes _,fun he =>
      ng ⟨y,((show i y ⤳ genericPoint X from he).antisymm (genericPoint_specializes _)).eq⟩⟩
  have h := height_strictMono hlt (π.height_lt_top _)
  rw [generic_height dim,i.height_of_isClosedImmersion] at h
  exact WithBot.coe_le_coe.mpr (show height y ≤ 1 from le_of_not_gt fun h' =>
    h.not_ge ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h'))

end DML.Ramification
