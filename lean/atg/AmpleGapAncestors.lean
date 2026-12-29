import AmpleGapBackward
import CostNorthcott
import GeneratedCurves

noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Specialization

variable {K : Type} [Field K] [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProper π]
    (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {k l : ℕ} (hk : k < l) (hgap : ((f.lineMap H)^k / H^l).IsAmple)

include fg hf ha hk hgap

theorem ample_gap_ancestors (x : X) (hx : x ∈ rational π) :
    (ancestors f (rational π) {x}).Finite := by
  obtain ⟨a,ha',rfl⟩ := hx
  obtain ⟨b,hb,_,v,hv⟩ := Geometric.generated_power ha
  have hgap' : ((f.lineMap (H^b))^k / (H^b)^l).IsAmple := by
    have hv := hgap.pow hb
    rw [div_pow,← pow_mul,← pow_mul,Nat.mul_comm k b,Nat.mul_comm l b,pow_mul,pow_mul] at hv
    simpa only [map_pow] using hv
  obtain ⟨t⟩ := exists_tests fg
  let g : Geometric K K (AlgebraicClosure ℚ) :=
    ⟨t.I,t.large,t.e,t.w,t.one_le,t.zero,t.one,t.add,t.mul,t.bound,t.northcott⟩
  obtain ⟨C,_,hC⟩ := g.backward_cost_ample_gap π f hf hk hgap' hv
    (fun _ : Fin 1 => a) (fun _ => ha')
  have hfin := g.finite_bounded_cost_points π hv C (ha.pow hb)
  refine (hfin.image Scheme.pt.support).subset ?_
  rintro _ ⟨⟨p,hp,rfl⟩,m,hm⟩
  have hp' : p.hom ≫ π = Sp.map (algebraMap K K) := by
    rw [hp,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
  exact ⟨p,⟨hp,hC p hp' 0 m hm⟩,rfl⟩

end DML.Graph
