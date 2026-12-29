import AxisTransverse
import ResidueNoncancel
import AxisPath
import AxisRay

/-! At a fixed singleton fibre on a totally invariant line, use
weights (d,1). Noncancellation in the residue of the final chart
gives the required lower bound on both transformed coordinates. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Eigen
variable [IsDominant f] {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}
variable [IsFinite f] (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (hpl : p ∈ l.carrier)
    (hc : IsClosed {p}) (hsg : (⇑f) ⁻¹' {p} = {p})
    {u : Axes K} (hu : u.Centered p)

include hf hd hp hl hpl hc hsg hu

theorem chart_from_weights {s : (space K).Raw} {v : (space K).Rawˣ}
    (hs : (hyperplane K).Reg s) (es : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (hpow : f.rawMap s = v.val * s^d)
    {A : ((space K).Os p)ˣ} (hj : ∃ j, y = u.coords j)
    (hxy : (space K).toFn p (s p) = (space K).toFn p A.val * (x*y^(d-1)))
    (hpath : (DivisorChart K W x y ∧ ChartPath K x y (u.coords 0) (u.coords 1)) ∨
       (DivisorChart K W y x ∧ ChartPath K y x (u.coords 0) (u.coords 1))) :
    ChartTest f u d := by
  have hW : ∀ a : (space K).Os p, 0 ≤ W ((space K).toFn p a) ∧
      (IsUnit a ↔ W ((space K).toFn p a) = 0) := by
    rcases hpath with ⟨E,path⟩|⟨E,path⟩ <;> exact value_germ hu hc E path
  have hunit (a : (space K).Os p) : IsUnit a → W ((space K).toFn p a) = 0 := (hW a).2.mp
  have hval : W x = 1 ∧ W y = 1 := by
    rcases hpath with ⟨E,_⟩|⟨E,_⟩
    · exact ⟨E.first,E.hy⟩
    exact ⟨E.hy,E.first⟩
  have hnc : ∀ a b : (space K).Os p, IsUnit a →
      W ((space K).toFn p a + x/y * (space K).toFn p b) = 0 := by
    rcases hpath with ⟨E,_⟩|⟨E,_⟩
    · exact residue_noncancel hc W hW _ E.direction
    simpa only [inv_div] using residue_noncancel_inv hc W hW _ E.direction
  have hny : y ≠ 0 := W.ne_top_iff.mp (by rw [hval.2]; exact WithTop.coe_ne_top)
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,B,⟨ht,m,hpm,et⟩,hB⟩ := axis_transverse hu j (hj ▸ hny)
  rw [← hj] at hB
  have hne : l.carrier ≠ m.carrier := by
    intro he
    have hna := different_weight hunit hd hval.1 hval.2 hxy hB
    obtain ⟨r,hpr,hr⟩ := other_direction hc l hpl
    obtain ⟨b,hb,eb⟩ := r.equation
    obtain ⟨_,_,L,_,_,hL,_,e,_⟩ := transverse_change hc l r r hr hr hpl hpr hpr
      hs ht hb hb es (by rw [he]; exact et) eb eb
    exact hna ⟨hL.unit,(mul_comm _ _).trans e.symm⟩
  obtain ⟨a,ha,hdiv⟩ := transverse_mod_line hf hp l m hne hl hc hpl hpm hsg hs ht es et
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hdiv
  have hfix : f p = p := hsg.ge (mem_singleton p)
  have hfs : fixedStalk f hfix (s p) = v.val p * s p ^ d :=
    (fixed_raw_value f hfix s).trans (congrFun hpow p)
  have hft : fixedStalk f hfix (t p) = a*t p^d + s p*b := by
    rw [fixed_raw_value,← hb,add_sub_cancel]
  obtain ⟨hfx,hfy⟩ := weighted_chart_values hd hfix hunit hval.1 hval.2 hnc A.isUnit B.isUnit
    (v.isUnit.apply p) ha hxy hB hfs hft
  rcases hpath with ⟨E,path⟩|⟨E,path⟩
  · exact ⟨W,x,y,E,path,hfx.ge,hfy.ge⟩
  exact ⟨W,y,x,E,path,hfy.ge,hfx.ge⟩

theorem invariant_line_chart : ChartTest f u d := by
  obtain ⟨s,v,hs,es,hpow⟩ := line_pull_power hf hd hp l hl
  obtain ⟨i,j,hij,a,A,hA⟩ := axis_ray u hu hc l hpl hs es
  obtain ⟨hy,W,hpath⟩ := axis_path hu hc i j hij a hd
  exact chart_from_weights hf hd hp hl hpl hc hsg hu hs es hpow (A := A) ⟨j,rfl⟩
    (by rw [div_mul_cancel₀ _ (pow_ne_zero _ hy)]; exact hA) hpath

end DML.ProjectivePlane
