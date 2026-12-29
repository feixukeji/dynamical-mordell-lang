module

public import UnitEvaluation

/-! A candidate has no nontrivial linear relation between units in
distinct constant classes. No bound on the arithmetic unit rank and
no subspace theorem are required for this geometric proof. -/
@[expose] public noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Vojta.Geometry

variable (t : ArithmeticCandidate) {U : t.r.c.X.Opens}
    {B ι : Type} [CommRing B] [Fintype ι] [Nonempty ι]

theorem unit_rigidity (thin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ)
    (v : U.toScheme ⟶ Sp B) (b : ι → Bˣ) (a : ι → t.K) (ha : ∀ i, a i ≠ 0)
    (eq : ∀ s : sectionsOf (U.ι ≫ t.r.c.π), ∑ i, a i * scalar v (b i) s.val = 0) :
    ∃ i l, i ≠ l ∧ ∀ x y : sectionsOf (U.ι ≫ t.r.c.π),
      scalar v (↑(b i / b l)) x.val = scalar v (↑(b i / b l)) y.val := by
  classical
  by_contra! varies
  let A := sectionsOf (U.ι ≫ t.r.c.π)
  let repeated (q : ι × ι) (i : ℕ) := ∃ r : t.K, ∃ᶠ n in atTop,
    t.r.c.orb n ∈ (t.r.c.chain.layer i).carrier ∧
      ∃ s : A, t.evaluates n s ∧ scalar v (↑(b q.1 / b q.2)) s.val = r
  have sp := Sparse.finite_union (Set.toFinite {q : ι × ι | q.1 ≠ q.2}) repeated (by
    intro q hq
    obtain ⟨x,y,h⟩ := varies q.1 q.2 hq
    exact t.sparse_scalar v _ x y h)
  apply Sparse.not_all
  apply ((t.r.c.sparse_boundary thin).union sp).mono
  intro i _
  by_cases hi : (t.r.c.chain.layer i).carrier ⊆ U
  case neg => exact Or.inl hi
  right
  obtain ⟨C,k,_,hr,_,dense,lift,Y,ρ,j,_,_,_,_,hj,dim,nb⟩ := t.layer_curve i
  let d := IsOpenImmersion.lift U.ι k (by rw [U.range_ι,hr]; exact hi)
  have hd : d ≫ U.ι = k := IsOpenImmersion.lift_fac ..
  let sect (s : sectionsOf (k ≫ t.r.c.π)) : A :=
    ⟨s.val ≫ d,by rw [Category.assoc,← Category.assoc d,hd,s.property]⟩
  have eval (s : sectionsOf (k ≫ t.r.c.π)) (u : B) :
      scalar (d ≫ v) u s.val = scalar v u (sect s).val := by
    change Sp.pre (s.val ≫ d ≫ v) u = Sp.pre ((s.val ≫ d) ≫ v) u
    rw [Category.assoc]
  obtain ⟨p,q,hpq,r,he⟩ := LogCurve.curve_ratio _ dense ρ dim j hj nb (d ≫ v) b a ha
    (fun s => by simpa only [eval] using eq (sect s))
  refine ⟨(p,q),hpq,r,(t.r.c.chain.layer i).minimal.hits.mono ?_⟩
  intro n hn
  obtain ⟨s,hs⟩ := lift n hn
  refine ⟨hn,sect s,?_,(eval s _).symm.trans (he s)⟩
  change U.ι ((s.val ≫ d) t.r.z) = _
  rw [← Scheme.Hom.comp_apply,Category.assoc,hd,Scheme.Hom.comp_apply,hs]

theorem dense_sections : LogCurve.DenseSections t.r.c.π := by
  apply dense_iff_closure_eq.mpr
  apply eq_univ_of_univ_subset
  rw [← t.r.c.full]
  apply hull_subset isClosed_closure
  intro n
  obtain ⟨s,hs⟩ := t.r.c.orbit_sections t.r.u t.r.z t.r.point n
  exact subset_closure ⟨s.val,s.property,t.r.z,hs⟩

theorem unit_class_relation [AlgebraicGeometry.IsIntegral U.toScheme]
    (thin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ)
    (v : U.toScheme ⟶ Sp B) (b : ι → Bˣ) (a : ι → t.K) (ha : ∀ i, a i ≠ 0)
    (eq : ∑ i, (U.ι ≫ t.r.c.π).spFn (a i) * v.spFn (b i) = 0) :
    ∃ i j, i ≠ j ∧ ∃ r : t.K, v.spFn (b i) = (U.ι ≫ t.r.c.π).spFn r * v.spFn (b j) := by
  let π := U.ι ≫ t.r.c.π
  have dense := LogCurve.dense_open t.dense_sections U.ι
  let f := ∑ i, π.spCoord (a i) * v.spCoord (b i)
  have hr (x : U.toScheme) : U.toScheme.RegAt x f := (U.toScheme.regAtSubring x).sum_mem
    fun i _ => (π.regAt_spCoord _ x).mul (v.regAt_spCoord _ x)
  have h0 : U.toScheme.atGen f = 0 := by
    simpa only [f,map_sum,map_mul,← Scheme.Hom.spFn_apply] using eq
  have ev (s : sectionsOf π) : ∑ i, a i * scalar v (b i) s.val = 0 := by
    let x : U.toScheme.pt t.K := ⟨s.val⟩
    have hv : f x.support = 0 := U.toScheme.toFn_injective _
      (((hr _).toFn.trans h0).trans (map_zero _).symm)
    have h : x.eval f = 0 := (congrArg x.evalOs hv).trans (map_zero _)
    simp only [x,f,map_sum,map_mul,LogCurve.eval_base π s,v.eval_spCoord] at h
    exact h
  obtain ⟨i,j,hij,he⟩ := t.unit_rigidity thin v b a ha ev
  obtain ⟨_,s,hs,_⟩ := dense.nonempty
  let u := (↑(b i / b j) : B)
  let r := scalar v u s
  let g := v.spCoord u - π.spCoord r
  have hg (y) : U.toScheme.RegAt y g := (U.toScheme.regAtSubring y).sub_mem
    (v.regAt_spCoord u y) (π.regAt_spCoord r y)
  have hv := LogCurve.atGen_zero π dense g hg (fun y => by
    unfold g
    rw [map_sub,LogCurve.eval_base π y,v.eval_spCoord,sub_eq_zero]
    exact he y ⟨s,hs⟩)
  unfold g at hv
  rw [map_sub,sub_eq_zero] at hv
  change v.spFn u = π.spFn r at hv
  unfold u at hv
  rw [div_eq_mul_inv,Units.val_mul,map_mul,map_units_inv,← div_eq_mul_inv] at hv
  exact ⟨i,j,hij,r,(div_eq_iff ((b j).isUnit.map _).ne_zero).mp hv⟩

end DML.ArithmeticCandidate
