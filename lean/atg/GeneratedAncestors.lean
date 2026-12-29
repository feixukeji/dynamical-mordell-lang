module

public import RationalVertices
public import GeneratedLifts
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-! Northcott on affine charts of the inverse tree. The chart and
clearing of denominators follow OAI's Height.LinearSystems. -/
@[expose] public noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Specialization

variable {K : Type} [Field K] [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProper π]
    (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) (a : X.pt K) (h : a.hom ≫ π = 𝟙 _)

include fg ha hd hp hf h in
theorem generated_coordinate {m : ℕ} {p r : X.Raw} (hm : (H^m).Reg p)
    (hr : X.RegOn (X.unitOpen p) r) :
    ∃ S : Set K, S.Finite ∧ ∀ x : X.pt K, x.hom ≫ π = 𝟙 _ → x.support ∈ X.unitOpen p →
      ∀ l, (⇑f)^[l] x.support = a.support → x.eval r ∈ S := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n,_,w,hw,he,_⟩ := ((eventually_gt_atTop 0).and (hm.eventually_extend_func hr)).exists
  let s : Fin 2 → X.Raw := ![p^n,w]
  have hs (j) : (H^(m*n)).Reg (s j) := by
    rw [pow_mul]
    fin_cases j
    · exact hm.pow n
    · exact hw
  obtain ⟨t⟩ := exists_tests fg
  let g : Geometric K K (AlgebraicClosure ℚ) :=
    ⟨t.I,t.large,t.e,t.w,t.one_le,t.zero,t.one,t.add,t.mul,t.bound,t.northcott⟩
  obtain ⟨C,hC⟩ := Geometric.backward_sections π g f hf ha hp hd s hs
    (fun _ : Fin 1 => a) (fun _ => h)
  refine ⟨_,g.northcott C,?_⟩
  intro x hx hu l hl
  have hx' : x.hom ≫ π = Sp.map (algebraMap K K) := by
    rw [hx,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
  have h0 : x.eval (s 0) ≠ 0 := by
    change x.eval (p^n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ ((hm.mem_unitOpen.mp hu).map x.evalOs).ne_zero
  have hh := (hC x hx' 0 l hl).ratio (j := 0) h0 1
  have eq : x.eval (s 1) = x.eval (s 0) * x.eval r := by
    rw [← map_mul]
    exact x.eval_congr (he _ hu)
  change g.Small ((x.eval (s 0))⁻¹ * x.eval (s 1)) C at hh
  rw [eq,inv_mul_cancel_left₀ h0] at hh
  exact hh

include fg ha hd hp hf h in
theorem generated_points :
    {x : X.pt K | x.hom ≫ π = 𝟙 _ ∧ ∃ l, (⇑f)^[l] x.support = a.support}.Finite := by
  obtain ⟨m,_,J,_,p,hm,haff⟩ := ha.exists_generates
  let U (j : J) := {x : X.pt K | x.hom ≫ π = 𝟙 _ ∧ x.support ∈ X.unitOpen (p j) ∧
    ∃ l, (⇑f)^[l] x.support = a.support}
  have hu (j : J) : (U j).Finite := by
    obtain ⟨c,he⟩ := AChart.exists_chart π (haff j)
    have hr (i : c.I) : X.RegOn (X.unitOpen (p j)) (c.z i) := he ▸ c.reg i
    choose S hS hB using fun i => generated_coordinate fg π f hf ha hd hp a h (hm.reg j) (hr i)
    refine Set.Finite.of_finite_image (f := fun x : X.pt K => c.ev x)
      ((Set.Finite.pi' hS).subset ?_) ?_
    · rintro _ ⟨x,⟨hx,hp',l,hl⟩,rfl⟩
      exact fun i => hB i x hx hp' l hl
    · rintro x ⟨hx,hx',_⟩ y ⟨hy,hy',_⟩ e
      exact c.pt_ext (by rwa [he]) (by rwa [he]) (Scheme.pt.ext (hx.trans hy.symm)) e
  refine (Set.finite_iUnion hu).subset ?_
  rintro x ⟨hx,hx'⟩
  obtain ⟨j,hj⟩ := hm.exists_isUnit x.support
  exact mem_iUnion.mpr ⟨j,hx,(hm.reg j).mem_unitOpen.mpr hj,hx'⟩

include fg ha hd hp hf in
theorem generated_ancestors (x : X) (hx : x ∈ rational π) :
    (ancestors f (rational π) {x}).Finite := by
  obtain ⟨a,ha',rfl⟩ := hx
  refine ((generated_points fg π f hf ha hd hp a ha').image Scheme.pt.support).subset ?_
  rintro _ ⟨⟨b,hb,rfl⟩,l,hl⟩
  exact ⟨b,⟨hb,l,hl⟩,rfl⟩

end DML.Graph
