module

public import CurveVertices

/-! The graph criterion in §3. The states remember all curve
memberships and distinguish every residual point and its ancestors.
This includes periodic vertices and preperiodic initial points. -/
@[expose] public noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Function Set TopologicalSpace

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (R : Set X) (hr : MapsTo f R R)

include hr in
theorem graph_criterion (dim : topologicalKrullDim X ≤ 2)
    (points : ∀ x ∈ R, (ancestors f R {x}).Finite)
    (curves : ∀ a : ℕ → X, (∀ i, a i ∈ vertices R) →
      (∀ i, f (a (i+1)) = a i) → ¬ Function.Injective a)
    (Y : Set X) (hy : IsClosed Y) : Uniform f R Y := by
  by_cases hp : genericPoint X ∈ Y
  · have e : Y = univ := eq_univ_of_univ_subset fun z _ =>
      (genericPoint_specializes z).mem_closed hy hp
    exact ⟨0,1,Nat.one_pos,fun _ _ _ _ => by simp [e]⟩
  let V := ancestors f (vertices R) (vertices R ∩ Y)
  have hv : V.Finite := finite_ancestors f _ _ (vertex_map R f hr)
    (vertices_finite R hy hp dim) (fun _ h => f.finite_preimage h) curves
  let U (z : X) := f ⁻¹' closure {z}
  have huc (z) : IsClosed (U z) := isClosed_closure.preimage f.continuous
  have hup (z) (hz : z ∈ V) : genericPoint X ∉ U z := by
    intro h
    change f (genericPoint X) ∈ closure {z} at h
    rw [fixes_generic f] at h
    exact hz.1.1 ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes _)).eq
  let P := residual R Y ∪ ⋃ z ∈ V, residual R (U z)
  have hP : P.Finite := (residual_finite R hy hp).union
    (hv.biUnion fun z hz => residual_finite R (huc z) (hup z hz))
  let B := ⋃ p ∈ P, ancestors f R {p}
  have sub : P ⊆ R := by
    rintro x (h|h)
    · exact h.1.1
    obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp h
    exact hz.1.1
  have hB : B.Finite := hP.biUnion fun z hz => points z (sub hz)
  have incl : P ⊆ B := fun p h => mem_iUnion₂.mpr ⟨p,h,sub h,0,rfl⟩
  have back (x) (hx : x ∈ R) (hb : f x ∈ B) : x ∈ B := by
    obtain ⟨p,hp,_,n,hn⟩ := mem_iUnion₂.mp hb
    exact mem_iUnion₂.mpr ⟨p,hp,hx,n+1,hn⟩
  let _ := hv.to_subtype
  let _ := hB.to_subtype
  let s (x : X) : Set V × Set B :=
    ({z | x ∈ closure {z.val}},{p | x = p.val})
  have point {x y} (he : s x = s y) (h : x ∈ B) : x = y :=
    (show y = (⟨x,h⟩ : B).val from
      (congrArg Prod.snd he).le (show (⟨x,h⟩ : B) ∈ (s x).2 from rfl)).symm
  have see (Z : Set X) (hc : IsClosed Z) (hz : vertices R ∩ Z ⊆ V)
      (hb : residual R Z ⊆ P) {x y : X} (hx : x ∈ R) (he : s x = s y)
      (h : x ∈ Z) : y ∈ Z := by
    by_cases h' : x ∈ residual R Z
    · exact point he (incl (hb h')) ▸ h
    obtain ⟨z,hz',hxz⟩ := not_forall.mp (show ¬ ∀ z ∈ vertices R ∩ Z, x ∉ closure {z}
      from fun hn => h' ⟨⟨hx,h⟩,hn⟩) |>.imp fun z hn => by push Not at hn; exact hn
    have hyz : y ∈ closure {z} := (congrArg Prod.fst he).le
      (show (⟨z,hz hz'⟩ : V) ∈ (s x).1 from hxz)
    exact (specializes_iff_mem_closure.mpr hyz).mem_closed hc hz'.2
  have start : vertices R ∩ Y ⊆ V := fun _ h => ⟨h.1,0,h⟩
  have next (z : V) : vertices R ∩ U z ⊆ V := by
    rintro w ⟨hw,hw'⟩
    have hfw := vertex_map R f hr hw
    have e := surface_specialization dim (specializes_iff_mem_closure.mpr hw')
      z.property.1.1 (vertex_not_closed R hfw)
    obtain ⟨n,hn⟩ := z.property.2
    exact ⟨hw,n+1,by rw [iterate_succ_apply,← e]; exact hn⟩
  apply uniform_of_states f R Y hr s
  · intro x hx y hy' e
    exact ⟨see Y hy start subset_union_left hx e,see Y hy start subset_union_left hy' e.symm⟩
  intro x hx y hy' e
  apply Prod.ext
  · ext z
    have hs : residual R (U z) ⊆ P := fun _ h =>
      Or.inr (mem_iUnion₂.mpr ⟨z.val,z.property,h⟩)
    exact ⟨see _ (huc z) (next z) hs hx e,see _ (huc z) (next z) hs hy' e.symm⟩
  · ext p
    change f x = p.val ↔ f y = p.val
    exact ⟨fun h => (point e (back x hx (h.symm ▸ p.property))) ▸ h,
      fun h => (point e.symm (back y hy' (h.symm ▸ p.property))) ▸ h⟩

end DML.Graph
