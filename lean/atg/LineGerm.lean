module

public import LineFibre
public import FixedGerm

/-! The differential of the plane map vanishes along each line mapping into a line at a singleton fibre. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

set_option backward.isDefEq.respectTransparency false in
private theorem mapOs'_comp_fixed {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (ha : a x = y) (hb : b y = z) :
    (a ≫ b).mapOs' x z ((Scheme.Hom.comp_apply a b x).trans ((congrArg b ha).trans hb)) =
      (a.mapOs' x y ha).comp (b.mapOs' y z hb) := by
  subst y
  subst z
  exact Scheme.Hom.comp_mapOs a b x

private theorem mapOs'_ideal_eq {X Y : Scheme.{0}} (a : X ⟶ Y) (x : X) (y : Y)
    (ha : a x = y) :
    (maximalIdeal (Y.Os y)).map (a.mapOs' x y ha) =
      (maximalIdeal (Y.Os (a x))).map (a.mapOs x) := by
  subst y
  rw [Scheme.Hom.mapOs'_rfl]

set_option backward.isDefEq.respectTransparency false in
theorem linePsi_isLocalHom {K : Type} [Field K] (l : Line K)
    (z : source K) (p : space K) (hz : l.incl z = p) :
    IsLocalHom (l.incl.mapOs' z p hz) := by
  subst p
  exact inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem linePsi_rawMap {K : Type} [Field K] (l : Line K)
    (z : source K) (p : space K) (hz : l.incl z = p) (s : (space K).Raw) :
    l.incl.mapOs' z p hz (s p) = l.incl.rawMap s z := by
  subst p
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem line_germ_square {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hfix : f p = p)
    (hs : (⇑f) ⁻¹' {p} = {p})
    (l m : Line K) (hr : Set.range (l.incl ≫ f) ⊆ m.carrier)
    (z : source K) (hz : l.incl z = p) (x : (space K).Os p)
    (hx : x ∈ maximalIdeal ((space K).Os p)) :
    l.incl.mapOs' z p hz (germ f p hfix x) ∈ maximalIdeal ((source K).Os z)^2 := by
  have hg : (l.incl ≫ f) z = p := (Scheme.Hom.comp_apply _ _ _).trans ((congrArg f hz).trans hfix)
  have hsq := line_fibre_square f hf hd hp hc hs l m hr z hz
  have hmap : (maximalIdeal ((space K).Os p)).map ((l.incl ≫ f).mapOs' z p hg) ≤
      maximalIdeal ((source K).Os z)^2 := by
    rw [mapOs'_ideal_eq]
    exact hsq
  have he := mapOs'_comp_fixed l.incl f z p p hz hfix
  change (l.incl ≫ f).mapOs' z p hg = _ at he
  apply hmap
  rw [he]
  exact Ideal.mem_map_of_mem _ hx

end DML.ProjectivePlane
