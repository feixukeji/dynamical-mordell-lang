module

public import AttractionOrder
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! The endomorphism of the local ring at a fixed point and its iterates. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

def germ (f : X ⟶ X) (z : X) (hf : f z = z) : X.Os z →+* X.Os z :=
  f.mapOs' z z hf

instance germ_isLocalHom (f : X ⟶ X) (z : X) (hf : f z = z) :
    IsLocalHom (germ f z hf) := by
  have aux (y : X) (h : f z = y) : IsLocalHom (f.mapOs' z y h) := by
    subst y
    exact inferInstance
  exact aux z hf

theorem germ_sub_mem {K : Type} [Field K] [IsAlgClosed K]
    (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) (z : X)
    (hz : IsClosed {z}) (hf : f z = z) (hover : f ≫ π = π) (x : X.Os z) :
    germ f z hf x - x ∈ maximalIdeal (X.Os z) := by
  have := IsProjective.isProper π
  let p := pointOfClosedPoint π z hz
  have hp : (⟨p⟩ : X.pt K).support = z := pointOfClosedPoint_apply π z hz _
  have he : p ≫ f = p := by
    apply DML.equal_on_sections π _ _
    · rw [Category.assoc, hover, pointOfClosedPoint_comp]
    · exact pointOfClosedPoint_comp ..
    · change f (p (show Sp K from IsLocalRing.closedPoint K)) = p (show Sp K from IsLocalRing.closedPoint K)
      have hp' : p (show Sp K from IsLocalRing.closedPoint K) = z := pointOfClosedPoint_apply π z hz _
      rw [hp', hf]
  have hpt : f.pt (⟨p⟩ : X.pt K) = ⟨p⟩ := Scheme.pt.ext he
  have hv : (((⟨p⟩ : X.pt K).evalOs' z hp).comp (germ f z hf)) =
      (⟨p⟩ : X.pt K).evalOs' z hp := by
    have hh := Scheme.pt.evalOs'_pt f (⟨p⟩ : X.pt K) z z hp hf
    simpa only [hpt, germ] using hh.symm
  rw [← maximalIdeal_comap ((⟨p⟩ : X.pt K).evalOs' z hp)]
  change (⟨p⟩ : X.pt K).evalOs' z hp (germ f z hf x - x) ∈ maximalIdeal K
  rw [map_sub, show (⟨p⟩ : X.pt K).evalOs' z hp (germ f z hf x) =
    (⟨p⟩ : X.pt K).evalOs' z hp x from DFunLike.congr_fun hv x, sub_self]
  exact Ideal.zero_mem _

private theorem mapOs_fixed_comp {Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (hf : f x = y) (hg : g y = z) :
    (f ≫ g).mapOs' x z ((Scheme.Hom.comp_apply f g x).trans ((congrArg g hf).trans hg)) =
      (f.mapOs' x y hf).comp (g.mapOs' y z hg) := by
  subst y
  subst z
  exact Scheme.Hom.comp_mapOs f g x

theorem germ_comp (f g : X ⟶ X) (z : X) (hf : f z = z) (hg : g z = z) :
    germ (f ≫ g) z ((Scheme.Hom.comp_apply f g z).trans ((congrArg g hf).trans hg)) =
      (germ f z hf).comp (germ g z hg) :=
  mapOs_fixed_comp f g z z z hf hg

set_option backward.isDefEq.respectTransparency false in
theorem germ_iterate_apply (f : X ⟶ X) (z : X) (hf : f z = z) (k : ℕ) (x : X.Os z) :
    (⇑(germ f z hf))^[k] x =
      germ (morphismIterate f k) z ((iterate_apply f k z).trans (iterate_fixed hf k)) x := by
  induction k generalizing x with
  | zero =>
    change x = ((𝟙 X : X ⟶ X).mapOs' z z _) x
    have hi : (𝟙 X : X ⟶ X).mapOs' z z (by simp) = RingHom.id _ := by
      simpa [Scheme.Hom.mapOs'] using Scheme.Hom.id_mapOs z
    rw [hi]; rfl
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    change _ = germ (morphismIterate f k ≫ f) z _ x
    rw [germ_comp (morphismIterate f k) f z
      ((iterate_apply f k z).trans (iterate_fixed hf k)) hf]
    rfl

private theorem fixed_ideal_eq (f : X ⟶ X) (z : X) (hf : f z = z) :
    (maximalIdeal (X.Os (f z))).map (f.mapOs z) =
      (maximalIdeal (X.Os z)).map (germ f z hf) := by
  have aux (w : X) (hw : f z = w) :
      (maximalIdeal (X.Os w)).map (f.mapOs' z w hw) =
        (maximalIdeal (X.Os (f z))).map (f.mapOs z) := by
    subst w
    rw [Scheme.Hom.mapOs'_rfl]
  exact (aux z hf).symm

theorem iterate_germ_mem_iff (f : X ⟶ X) (z : X) (hf : f z = z) (k n : ℕ) :
    (∀ x ∈ maximalIdeal (X.Os z), (⇑(germ f z hf))^[k] x ∈ maximalIdeal (X.Os z)^n) ↔
      localIdeal f z k ≤ maximalIdeal (X.Os z)^n := by
  have hk : morphismIterate f k z = z := (iterate_apply f k z).trans (iterate_fixed hf k)
  have he : localIdeal f z k = (maximalIdeal (X.Os z)).map
      (germ (morphismIterate f k) z hk) := fixed_ideal_eq _ _ hk
  rw [he, Ideal.map_le_iff_le_comap]
  constructor
  · intro h x hx
    change germ (morphismIterate f k) z hk x ∈ maximalIdeal (X.Os z)^n
    rw [← germ_iterate_apply]
    exact h x hx
  · intro h x hx
    rw [germ_iterate_apply]
    exact h hx

end DML.Ramification
