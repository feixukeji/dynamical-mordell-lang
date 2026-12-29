import TransverseLinear
import ParameterOrder

/-! Track the lowest nonzero order along one chosen line equation.
A transverse passage preserves this order. A pure quadratic pullback
at a full point doubles it. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension Function
variable [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))

def RayOrderAt (g : space K ⟶ space K) (p : space K) (l : Line K) (n : ℕ) : Prop :=
  g p ∈ l.carrier ∧ fibreIdeal g p ≤ maximalIdeal ((space K).Os p)^n ∧
    ∀ s : (space K).Raw, (hyperplane K).Reg s →
      (∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) →
      g.rawMap s p ∉ maximalIdeal ((space K).Os p)^(n+1)

theorem ray_begin (hc : IsClosed {p}) (hpl : p ∈ l.carrier) :
    RayOrderAt (𝟙 (space K)) p l 1 := by
  obtain ⟨m,hpm,hne⟩ := other_direction hc l hpl
  refine ⟨hpl,by rw [pow_one]; exact map_maximalIdeal_le _,fun s h e => ?_⟩
  rw [Scheme.Hom.id_rawMap]
  exact section_not_square m l hne.symm hc hpm hpl h e

variable {g : space K ⟶ space K} {n : ℕ} {m r : Line K}

omit [CharZero K] in
theorem RayOrderAt.defect (h : RayOrderAt g p l n) :
    ¬ fibreIdeal g p ≤ maximalIdeal ((space K).Os p)^(n+1) := by
  intro hh
  obtain ⟨s,hs,he⟩ := l.equation
  exact h.2.2 _ hs he (hh (Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((he _).mpr h.1))))

include hf hp

theorem RayOrderAt.transverse (h : RayOrderAt g p l n) (hn : 0 < n)
    (hc : Sole f (g p)) (hdef : ¬ FullAt f (g p))
    (hl : (⇑f) ⁻¹' m.carrier = l.carrier)
    (hr : f (g p) ∈ r.carrier) (hne : m.carrier ≠ r.carrier) :
    RayOrderAt (g ≫ f) p r n := by
  obtain ⟨s,hs,es⟩ := l.equation
  refine ⟨hr,?_,fun t ht et hmem => ?_⟩
  · rw [fibre_comp]
    exact (Ideal.map_mono (map_maximalIdeal_le (f.mapOs (g p)))).trans h.2.1
  obtain ⟨a,ha,he⟩ := transverse_linear hf hp hc hdef hl h.1 hr hne hs ht es et
  have hm := Ideal.mem_map_of_mem (g.mapOs p) he
  rw [Ideal.map_pow,map_sub,map_mul] at hm
  have hle := (pow_le_pow_left' h.2.1 2)
  rw [← pow_mul] at hle
  have hm' := Ideal.pow_le_pow_right (by omega : n+1 ≤ n*2) (hle hm)
  rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,Scheme.Hom.rawMap_apply g] at hmem
  have hh := (maximalIdeal ((space K).Os p)^(n+1)).sub_mem hmem hm'
  rw [sub_sub_cancel] at hh
  exact h.2.2 s hs es ((Ideal.mul_unit_mem_iff_mem _ (ha.map _)).mp hh)

theorem RayOrderAt.double (h : RayOrderAt g p l n) (hc : IsClosed {p})
    (hc' : IsClosed {g p}) (ho : FullAt f (g p))
    (hl : (⇑f) ⁻¹' m.carrier = l.carrier) :
    RayOrderAt (g ≫ f) p m (n*2) := by
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  obtain ⟨s,hs,es⟩ := l.equation
  refine ⟨hl.ge h.1,?_,fun t ht et hmem => ?_⟩
  · rw [fibre_comp,pow_mul]
    refine (Ideal.map_mono (full_fibre_iff.mp ho)).trans ?_
    rw [Ideal.map_pow]
    exact pow_le_pow_left' h.2.1 _
  have he := (moving_boundary_power hf (by decide : 1 < 2) hp l m hl hc' hs ht es et).map
    (g.mapOs p)
  rw [map_pow] at he
  have hh := Ideal.span_singleton_eq_span_singleton.mpr he
  rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,Scheme.Hom.rawMap_apply g] at hmem
  apply surface_power_order (plane_embedding_dim hc) (h.2.2 s hs es) 2
  exact (Ideal.span_singleton_le_iff_mem _).mp (hh.ge.trans
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem))

end DML.ProjectivePlane
