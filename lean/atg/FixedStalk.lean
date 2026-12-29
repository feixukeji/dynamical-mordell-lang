module

public import MaximalFibre
public import FixedGerm

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing

variable {X : Scheme.{0}}

def fixedStalk (f : X ⟶ X) {z : X} (hz : f z = z) : X.Os z →+* X.Os z :=
  f.mapOs' z z hz

private theorem fixedStalk_flat (f : X ⟶ X) [Flat f] {z : X} (hz : f z = z) :
    (fixedStalk f hz).Flat := by
  have aux (w : X) (hw : f z = w) : (f.mapOs' z w hw).Flat := by
    subst w
    rw [Scheme.Hom.mapOs'_rfl]
    exact Flat.stalkMap f z
  exact aux z hz

theorem fixedStalk_ideal (f : X ⟶ X) {z : X} (hz : f z = z) :
    (maximalIdeal (X.Os z)).map (fixedStalk f hz) = DML.Extension.fibreIdeal f z := by
  have aux (w : X) (hw : f z = w) :
      (maximalIdeal (X.Os w)).map (f.mapOs' z w hw) =
        (maximalIdeal (X.Os (f z))).map (f.mapOs z) := by
    subst w
    rw [Scheme.Hom.mapOs'_rfl]
  exact aux z hz

instance fixedStalk_isLocalHom (f : X ⟶ X) {z : X} (hz : f z = z) :
    IsLocalHom (fixedStalk f hz) := by
  change IsLocalHom (f.mapOs' z z hz)
  have aux (w : X) (hw : f z = w) : IsLocalHom (f.mapOs' z w hw) := by
    subst w
    rw [Scheme.Hom.mapOs'_rfl]
    infer_instance
  exact aux z hz

theorem fixedStalk_length (f : X ⟶ X) [Flat f] {z : X} (hz : f z = z)
    (I : Ideal (X.Os z)) :
    Module.length (X.Os z) (X.Os z ⧸ I.map (fixedStalk f hz)) =
      localLength f z * Module.length (X.Os z) (X.Os z ⧸ I) := by
  have hh := (fixedStalk_flat f hz).length_map I
  rw [fixedStalk_ideal f hz] at hh
  change _ = _ * localLength f z at hh
  exact hh.trans (mul_comm ..)

theorem fixedStalk_toFn [AlgebraicGeometry.IsIntegral X] (f : X ⟶ X) [IsDominant f]
    {z : X} (hz : f z = z) (x : X.Os z) :
    X.toFn z (fixedStalk f hz x) = f.mapFn (X.toFn z x) := by
  have aux (w : X) (hw : f z = w) (a : X.Os w) :
      X.toFn z (f.mapOs' z w hw a) = f.mapFn (X.toFn w a) := by
    subst w
    rw [Scheme.Hom.mapOs'_rfl]
    exact (f.mapFn_toFn z a).symm
  exact aux z hz x

end DML.Ramification
