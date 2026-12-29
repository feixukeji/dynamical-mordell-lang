import WeightedChartValues

/-! Each centred affine coordinate is the equation of a line
through the point divided by a section invertible there. -/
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

omit [CharZero K] in
theorem axis_transverse {u : Axes K} (hc : u.Centered p)
    (j : Fin 2) (hne : u.coords j ≠ 0) :
    ∃ (t : (space K).Raw) (B : ((space K).Os p)ˣ),
      RayAt p t ∧ (space K).toFn p (t p) = (space K).toFn p B.val * u.coords j := by
  let t : (space K).Raw := PSpace.poly (u.translated j)
  have ht : (hyperplane K).Reg t := by
    simpa [t,hyperplane] using PSpace.reg_poly (u.translated_degree j)
  have hf : (space K).atGen t = Axes.xGen K u.i * u.coords j := by
    unfold t
    rw [Axes.generic_value hc _ (u.translated_degree j),u.restrict_translated,aeval_X,pow_one]
  obtain ⟨a,ha⟩ := exists_linear_row _ (u.translated_degree j)
  have ha' : a ≠ 0 := by
    intro h
    have hn : (space K).atGen t ≠ 0 := hf.symm ▸ mul_ne_zero hc.gen_ne hne
    apply hn
    unfold t
    rw [ha,h]
    simp [linForm]
  obtain ⟨m,hm⟩ := Line.of_combination a ha'
  have he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier := by
    unfold t
    rw [ha,poly_linForm]
    exact hm
  have hpm : p ∈ m.carrier := by
    apply (he _).mp
    intro hu
    have hh := (hc.2 _ (u.translated_degree j)).mpr hu
    rw [u.restrict_translated] at hh
    exact hh (by simp)
  refine ⟨t,hc.1.unit,⟨ht,m,hpm,he⟩,?_⟩
  change (space K).toFn p (t p) = (space K).toFn p (coord K u.i p) * u.coords j
  rw [(ht p).toFn,((PSpace.reg_relX (Sp K) u.i) p).toFn,hf,← mul_assoc]

omit [CharZero K] [IsAlgClosed K] in
theorem different_weight {A B : ((space K).Os p)ˣ}
    (hW : ∀ r : (space K).Os p, IsUnit r → W ((space K).toFn p r) = 0)
    (hd : 1 < d) (hx : W x = 1) (hy : W y = 1)
    {s t : (space K).Raw}
    (hs : (space K).toFn p (s p) = (space K).toFn p A.val * (x*y^(d-1)))
    (ht : (space K).toFn p (t p) = (space K).toFn p B.val * y) :
    ¬ Associated (s p) (t p) := by
  rintro ⟨v,hv⟩
  have hh := congrArg (fun a => W ((space K).toFn p a)) hv
  rw [map_mul,hs,ht,W.map_mul,W.map_mul,W.map_mul,W.map_mul,hW _ A.isUnit,
    hW _ B.isUnit,hW _ v.isUnit,hx,W.map_pow,hy,zero_add,zero_add,add_zero,
    ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one,← WithTop.coe_add,
    WithTop.coe_inj] at hh
  omega

end DML.ProjectivePlane
