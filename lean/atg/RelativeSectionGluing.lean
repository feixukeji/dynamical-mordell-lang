import RelativeVolumeLeibniz

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

private theorem derivative_normalize {R T : Type} [CommRing R] [CommRing T]
    (v : R →+* T) (D : R → R)
    (hd : ∀ a b, D (a*b) = a * D b + b * D a)
    (q : R) (hq : v q = 0) (a b : R) (hab : a*b = 1) :
    v (D (a*q) * b) = v (D q) := by
  rw [hd]
  have hu : v a * v b = 1 := by rw [← map_mul, hab, map_one]
  simp only [map_mul, map_add, hq, zero_mul, add_zero]
  calc
    _ = (v a * v b) * v (D q) := by ring
    _ = _ := by rw [hu, one_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem section_line_trivial_of_derivatives {X B : Scheme.{0}} (p : X ⟶ B)
    (h : SmoothN p 1) (s : B ⟶ X) {L : X.Line} {q : X.Raw}
    (hq : L.Reg q) (hz : ∀ y : B, s.mapOs y (q (s y)) = 0)
    (hb : ∀ y : B, ∃ b : Module.Basis (Fin 1) (X.Os (s y)) ((cotangent p).stalk (s y)),
      b 0 = cotangent.dx p (s y) (q (s y))) :
    (s.lineMap (canonical p * L)).Isomorphic 1 := by
  classical
  let W : X.Raw := fun x => h.volume x (fun _ => q x)
  let w : B.Raw := s.rawMap W
  have hw : (s.lineMap (canonical p * L)).Reg w := by
    intro y
    obtain ⟨u,hu⟩ := L.exists_frame (s y)
    let a : X.Raw := (u⁻¹).val
    let b : X.Raw := u.val
    have hab : ∀ x : X, (show X.Os x from a x) * (show X.Os x from b x) = 1 := by
      intro x
      exact congrFun (show (u⁻¹).val * u.val = 1 from Units.inv_mul u) x
    have hqu : X.RegAt (s y) (a*q) := X.regAt_𝒪.mp (hu.frame_iff.mp (hq (s y)))
    let V : X.Raw := fun x => h.volume x (fun _ => (a * q) x) * (show X.Os x from b x)
    have hV : (canonical p * L).RegAt (s y) V := by
      have hv : (canonical p).RegAt (s y)
          (fun x => h.volume x (fun _ => (a * q) x)) :=
        h.cot.regAt_volume (fun _ => cotangent.regAt_dx p hqu)
      exact hv.mul hu
    have he : s.rawMap V = w := by
      funext z
      have hd : ∀ a b : X.Os (s z),
          h.volume (s z) (fun _ => a*b) =
            a * h.volume (s z) (fun _ => b) + b * h.volume (s z) (fun _ => a) :=
        relative_volume_leibniz h (s z)
      have he' := derivative_normalize (s.mapOs z)
        (fun v => h.volume (s z) (fun _ => v)) hd (q (s z)) (hz z)
        (a (s z)) (b (s z)) (hab (s z))
      exact he'
    have hh := hV.pull s y
    rw [he] at hh
    exact hh
  have hu : IsUnit w := by
    apply Pi.isUnit_iff.mpr
    intro y
    obtain ⟨b,hb'⟩ := hb y
    have hv : IsUnit (h.volume (s y) (fun _ => q (s y))) := by
      apply (h.cot.isUnit_volume_iff _).mpr
      refine ⟨b,?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hb'
    exact hv.map (s.mapOs y)
  have hi : (1 : B.Line).Isomorphic (s.lineMap (canonical p * L)) := by
    refine ⟨hu.unit,?_⟩
    rw [principal_mul_eq_iff]
    simpa using hw
  exact hi.symm

end DML.Ramification
