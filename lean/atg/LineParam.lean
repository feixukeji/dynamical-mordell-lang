module

public import PlaneGeometry
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat

/-! Linear inclusions through pairs of distinct rational points. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem relMat_hyperplane {S : Scheme.{0}} {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι Γ(S, ⊤)) (h : PSpace.MatInj A) :
    ((PSpace.relMat A h).hom.lineMap (PSpace.relO1 S κ)).Isomorphic (PSpace.relO1 S ι) := by
  have hg := ((h.map (PSpace.rel ι S).π.appTop.hom).generates
    (PSpace.generates_relX S ι)).reg
  have hi := (PSpace.hasCoords_relMat A h).lineMap_isomorphic hg
  convert hi using 1
  exact PSpace.lineMap_relO1 (show S ⨯ PSpace ι ⟶ S ⨯ PSpace κ from (PSpace.relMat A h).hom)

set_option backward.isDefEq.respectTransparency false in
theorem rep_pair_independent {ι K : Type} [Field K]
    {x y : (PSpace ι).pt K} {v w : ι → K}
    (hv : PSpace.Rep x v) (hw : PSpace.Rep y w) (hxy : x ≠ y) :
    LinearIndependent K ![v,w] := by
  apply linearIndependent_fin2.mpr
  change w ≠ 0 ∧ ∀ a : K, a • w ≠ v
  constructor
  · obtain ⟨i,hi⟩ := PSpace.Unimod.exists_isUnit hw.unimod
    exact fun he => hi.ne_zero (by rw [he]; rfl)
  · intro a he
    apply hxy
    apply (hv.eq_iff_cross hw).mpr
    intro i j
    have hi := congrFun he i
    have hj := congrFun he j
    change a * w i = v i at hi
    change a * w j = v j at hj
    rw [← hi, ← hj]
    ring

theorem matInj_of_independent {m n K : Type} [Field K] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) (h : LinearIndependent K A.col) :
    PSpace.MatInj A := by
  have hi : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hi)
  classical
  refine PSpace.MatInj.of_left (LinearMap.toMatrix' g) ?_
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

set_option backward.isDefEq.respectTransparency false in
theorem exists_relMat_through {K : Type} [Field K]
    (x y : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K))
    (hxy : x ≠ y) :
    ∃ (A : Matrix (Fin 3) (Fin 2) Γ(Sp K, ⊤)) (h : PSpace.MatInj A),
      x ∈ Set.range (PSpace.relMat A h).pt ∧ y ∈ Set.range (PSpace.relMat A h).pt := by
  classical
  obtain ⟨v,hv⟩ := PSpace.exists_rep (PSpace.relPt x)
  obtain ⟨w,hw⟩ := PSpace.exists_rep (PSpace.relPt y)
  have hne : PSpace.relPt x ≠ PSpace.relPt y := fun e => hxy (PSpace.relPt_injective e)
  have hind := rep_pair_independent hv hw hne
  let A₀ : Matrix (Fin 3) (Fin 2) K := fun i j => (![v,w] : Fin 2 → Fin 3 → K) j i
  have h₀ : PSpace.MatInj A₀ := matInj_of_independent A₀ hind
  let A := A₀.map (Sp.global (R := K)).toRingHom
  have hA : PSpace.MatInj A := h₀.map _
  have he : A.map (⟨𝟙 _⟩ : (Sp K).pt K).evalTop = A₀ := by
    ext i j
    simp [A, Scheme.pt.evalTop]
  refine ⟨A,hA,?_,?_⟩
  · apply (PSpace.relMat_pt_range A hA hv).mpr
    rw [he]
    exact ⟨Pi.single 0 1, by
      ext i
      simp [Matrix.mulVec, dotProduct, A₀, Pi.single_apply]⟩
  · apply (PSpace.relMat_pt_range A hA hw).mpr
    rw [he]
    exact ⟨Pi.single 1 1, by
      ext i
      simp [Matrix.mulVec, dotProduct, A₀, Pi.single_apply]⟩

set_option backward.isDefEq.respectTransparency false in
def closedRelativePoint {K : Type} [Field K] [IsAlgClosed K]
    (p : space K) (hp : IsClosed {p}) :
    (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) := by
  haveI : LocallyOfFiniteType (base K) :=
    inferInstanceAs (LocallyOfFiniteType (PSpace.rel (Fin 3) (Sp K)).π)
  refine ⟨⟨pointOfClosedPoint (base K) p hp⟩, ?_⟩
  exact Scheme.pt.ext (pointOfClosedPoint_comp (base K) p hp)

set_option backward.isDefEq.respectTransparency false in
theorem closedRelativePoint_support {K : Type} [Field K] [IsAlgClosed K]
    (p : space K) (hp : IsClosed {p}) :
    (closedRelativePoint p hp).val.support = p := by
  have : LocallyOfFiniteType (base K) :=
    inferInstanceAs (LocallyOfFiniteType (PSpace.rel (Fin 3) (Sp K)).π)
  change (pointOfClosedPoint (base K) p hp) (show Sp K from IsLocalRing.closedPoint K) = p
  exact pointOfClosedPoint_apply (base K) p hp _

set_option backward.isDefEq.respectTransparency false in
theorem exists_line_through {K : Type} [Field K] [IsAlgClosed K]
    (p q : space K) (hp : IsClosed {p}) (hq : IsClosed {q}) (hpq : p ≠ q) :
    ∃ (A : Matrix (Fin 3) (Fin 2) Γ(Sp K, ⊤)) (h : PSpace.MatInj A),
      p ∈ Set.range (PSpace.relMat A h).hom ∧ q ∈ Set.range (PSpace.relMat A h).hom := by
  let x := closedRelativePoint p hp
  let y := closedRelativePoint q hq
  have hx : x ≠ y := fun he => hpq ((closedRelativePoint_support p hp).symm.trans
    ((congrArg (fun t : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) =>
      t.val.support) he).trans (closedRelativePoint_support q hq)))
  obtain ⟨A,h,hx',hy'⟩ := exists_relMat_through x y hx
  refine ⟨A,h,?_,?_⟩
  · obtain ⟨u,hu⟩ := hx'
    refine ⟨u.val.support, ?_⟩
    have he := congrArg (fun t : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) =>
      t.val.support) hu
    change (PSpace.relMat A h).hom u.val.support = x.val.support at he
    exact he.trans (closedRelativePoint_support p hp)
  · obtain ⟨u,hu⟩ := hy'
    refine ⟨u.val.support, ?_⟩
    have he := congrArg (fun t : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) =>
      t.val.support) hu
    change (PSpace.relMat A h).hom u.val.support = y.val.support at he
    exact he.trans (closedRelativePoint_support q hq)

end DML.ProjectivePlane
