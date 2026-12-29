module

public import FormCommonZeros
public import CenteredAxes
public import PowerSupport

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace MvPolynomial IsLocalRing
open DML.Eigen OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

private def stdAxes (K : Type) [Field K] (i : Fin 3) : Axes K :=
  ⟨i, i.succAboveOrderIso.toEquiv.trans
    (Equiv.subtypeEquivRight (by intro j; simp)), 0⟩

private noncomputable def pointVec {K : Type} [Field K] [IsAlgClosed K]
    (z : space K) (hz : IsClosed {z}) : Fin 3 → K :=
  fun i => (closedRelativePoint z hz).val.eval (PSpace.relX (Sp K) i)

private theorem pointVec_rep {K : Type} [Field K] [IsAlgClosed K]
    (z : space K) (hz : IsClosed {z}) :
    PSpace.Rep (PSpace.relPt (closedRelativePoint z hz)) (pointVec z hz) :=
  (PSpace.hasCoords_relX (Sp K)).rep (closedRelativePoint z hz).val

private theorem pointVec_zero {K : Type} [Field K] [IsAlgClosed K]
    {z : space K} (hz : IsClosed {z}) {P : Form K}
    (h : ¬ IsUnit (PSpace.poly P z)) :
    ((MvPolynomial.eval (pointVec z hz)) P) = 0 := by
  have hx : (closedRelativePoint z hz).val.hom ≫ base K = 𝟙 _ :=
    congrArg Scheme.pt.hom (closedRelativePoint z hz).property
  have he : (Scheme.Hom.pt (base K) (closedRelativePoint z hz).val).toRingHom =
      RingHom.id K := by
    have hpt : (base K).pt (closedRelativePoint z hz).val = Sp.pt (RingHom.id K) :=
      Scheme.pt.ext (hx.trans Sp.map_id.symm)
    rw [hpt, Sp.toRingHom_pt]
  have hh := (Scheme.pt.eval_eq_zero_iff (closedRelativePoint z hz).val
    (PSpace.poly P)).mpr
    (mem_nonunits_iff.mpr (by rw [closedRelativePoint_support]; exact h))
  have he' := PSpace.eval_poly (closedRelativePoint z hz).val P
  change (closedRelativePoint z hz).val.eval (PSpace.poly P) = _ at he'
  rw [he'] at hh
  change (MvPolynomial.eval₂Hom ((Scheme.Hom.pt (base K) (closedRelativePoint z hz).val).toRingHom)
    (pointVec z hz)) P = 0 at hh
  rw [he] at hh
  exact hh

private theorem pointVec_ne {K : Type} [Field K] [IsAlgClosed K]
    {z : space K} (hz : IsClosed {z}) {i : Fin 3}
    (hi : z ∈ PSpace.relChart (Sp K) i) : pointVec z hz i ≠ 0 := by
  have hu := (PSpace.isUnit_relX (Sp K) i z).mpr hi
  rw [← closedRelativePoint_support z hz] at hu
  have hh := ((Scheme.pt.eval_eq_zero_iff (closedRelativePoint z hz).val
    (PSpace.relX (Sp K) i)).mp)
  intro he
  exact (mem_nonunits_iff.mp (hh he)) hu

private noncomputable def chartVec {K : Type} [Field K] [IsAlgClosed K]
    (i : Fin 3) (z : space K) (hz : IsClosed {z}) : Fin 2 → K :=
  fun j => pointVec z hz ((stdAxes K i).idx j) / pointVec z hz i

private theorem chartVec_zero {K : Type} [Field K] [IsAlgClosed K]
    {z : space K} (hz : IsClosed {z}) (i : Fin 3)
    (hi : z ∈ PSpace.relChart (Sp K) i) {n : ℕ} {P : Form K}
    (hp : P.IsHomogeneous n) (h : ¬ IsUnit (PSpace.poly P z)) :
    MvPolynomial.eval (chartVec i z hz) ((stdAxes K i).restrict P) = 0 := by
  let u := stdAxes K i
  let f : Form K →+* K := MvPolynomial.eval (pointVec z hz)
  let g : Poly K →+* K := MvPolynomial.eval (chartVec i z hz)
  have hc (c : K) : f (C c) = g (C c) := by simp [f,g]
  have hn : f (X u.i) ≠ 0 := by simpa [f,u,stdAxes] using pointVec_ne hz hi
  have he (j : Fin 2) : g (X j) = f (X (u.idx j)) / f (X u.i) - g (C (u.c j)) := by
    simp [f,g,chartVec,u,stdAxes]
  have hh := u.scale hp f g hc hn he
  have hz' : f P = 0 := pointVec_zero hz h
  rw [hz'] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hn)

private theorem chartVec_inj {K : Type} [Field K] [IsAlgClosed K]
    (i : Fin 3) {z z' : space K} (hz : IsClosed {z}) (hz' : IsClosed {z'})
    (hi : z ∈ PSpace.relChart (Sp K) i) (hi' : z' ∈ PSpace.relChart (Sp K) i)
    (he : chartVec i z hz = chartVec i z' hz') : z = z' := by
  have hn := pointVec_ne hz hi
  have hn' := pointVec_ne hz' hi'
  let u := stdAxes K i
  have hratio (k : Fin 3) :
      pointVec z hz k / pointVec z hz i = pointVec z' hz' k / pointVec z' hz' i := by
    rcases u.cases k with hk|⟨j,hk⟩
    · change k = i at hk
      subst k
      rw [div_self hn, div_self hn']
    · subst k
      exact congrFun he j
  have hcross (k l : Fin 3) :
      pointVec z hz k * pointVec z' hz' l = pointVec z hz l * pointVec z' hz' k := by
    have h1 := (div_eq_div_iff hn hn').mp (hratio k)
    have h2 := (div_eq_div_iff hn hn').mp (hratio l)
    apply (mul_right_cancel₀ hn')
    calc
      _ = (pointVec z hz k * pointVec z' hz' i) * pointVec z' hz' l := by ring
      _ = _ := by rw [h1]; linear_combination - (pointVec z' hz' k) * h2
  have hh : closedRelativePoint z hz = closedRelativePoint z' hz' :=
    PSpace.relPt_injective ((pointVec_rep z hz).eq_iff_cross (pointVec_rep z' hz') |>.mpr hcross)
  exact (closedRelativePoint_support z hz).symm.trans
    ((congrArg (fun x : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) =>
      x.val.support) hh).trans (closedRelativePoint_support z' hz'))

private theorem chart_common_finite {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (P Q : Form K) (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous m)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : IsRelPrime P Q) (i : Fin 3) :
    {z : space K | IsClosed {z} ∧ z ∈ PSpace.relChart (Sp K) i ∧
      z ∈ zeroSet P ∩ zeroSet Q}.Finite := by
  classical
  let u := stdAxes K i
  have hp' : u.restrict P ≠ 0 := by
    intro he
    apply hP
    apply u.restrict_injective_homogeneous hp (isHomogeneous_zero _ _ _)
    simpa using he
  have hq' : u.restrict Q ≠ 0 := by
    intro he
    apply hQ
    apply u.restrict_injective_homogeneous hq (isHomogeneous_zero _ _ _)
    simpa using he
  let T := {z : space K | IsClosed {z} ∧ z ∈ PSpace.relChart (Sp K) i ∧
      z ∈ zeroSet P ∩ zeroSet Q}
  have hf := affine_common_finite _ _ hp' hq' (u.restrict_relPrime hp hq hP hQ h)
  let f : T → (Fin 2 → K) := fun z => chartVec i z.val z.property.1
  have hinj : Function.Injective f := by
    intro z z' he
    exact Subtype.ext (chartVec_inj i z.property.1 z'.property.1 z.property.2.1 z'.property.2.1 he)
  have hm : ∀ z : T, f z ∈ {v : Fin 2 → K | eval v (u.restrict P) = 0 ∧
      eval v (u.restrict Q) = 0} := fun z =>
    ⟨chartVec_zero z.property.1 i z.property.2.1 hp z.property.2.2.1,
      chartVec_zero z.property.1 i z.property.2.1 hq z.property.2.2.2⟩
  have : Finite {v : Fin 2 → K | eval v (u.restrict P) = 0 ∧ eval v (u.restrict Q) = 0} :=
    Set.finite_coe_iff.mpr hf
  have : Finite T := Finite.of_injective (fun z : T => (⟨f z,hm z⟩ : {v : Fin 2 → K |
      eval v (u.restrict P) = 0 ∧ eval v (u.restrict Q) = 0}))
    (fun _ _ he => hinj (congrArg Subtype.val he))
  exact Set.toFinite T

theorem common_plane_finite {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (P Q : Form K) (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous m)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : IsRelPrime P Q) :
    (zeroSet P ∩ zeroSet Q).Finite := by
  classical
  have := IsProjective.isProper (base K)
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have hc (R : Form K) {d : ℕ} (hr : R.IsHomogeneous d) : IsClosed (zeroSet R) := by
    have hr' := PSpace.reg_poly hr
    have hr'' : zeroSet R = ((space K).unitOpen (PSpace.poly R) : Set _)ᶜ := by
      ext z
      exact (not_congr hr'.mem_unitOpen).symm
    rw [hr'']
    exact ((space K).unitOpen _).isOpen.isClosed_compl
  let Z := zeroSet P ∩ zeroSet Q
  have hZ : IsClosed Z := (hc P hp).inter (hc Q hq)
  have hfin : (Z ∩ closedPoints (space K)).Finite := by
    apply (Set.finite_iUnion (fun i : Fin 3 => chart_common_finite P Q hp hq hP hQ h i)).subset
    intro z hz
    obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp K) z
    exact Set.mem_iUnion.mpr ⟨i,hz.2,hi,hz.1⟩
  have hclosed : IsClosed (Z ∩ closedPoints (space K)) := by
    have he : Z ∩ closedPoints (space K) = ⋃ z ∈ Z ∩ closedPoints (space K), ({z} : Set (space K)) := by
      ext z
      simp
    rw [he]
    exact hfin.isClosed_biUnion fun z hz => hz.2
  have he := JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed
  rw [hclosed.closure_eq,hZ.closure_eq] at he
  change Z.Finite
  rw [← he]
  exact hfin

end DML.ProjectivePlane
