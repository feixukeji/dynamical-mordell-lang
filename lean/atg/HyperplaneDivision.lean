module

public import PlaneGeometry
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
private theorem eval_zero_of_plane_nonunit {K : Type} [Field K] [IsAlgClosed K]
    {d : ℕ} (P : MvPolynomial (Fin 3) K) (hp : P.IsHomogeneous d)
    (v : Fin 3 → K) (hv : ∃ j, v j ≠ 0)
    (h : ∀ z : space K, (∀ i, v i = 0 → ¬ IsUnit (PSpace.relX (Sp K) i z)) →
      ¬ IsUnit (PSpace.poly P z)) :
    MvPolynomial.eval v P = 0 := by
  classical
  obtain ⟨j,hj⟩ := hv
  have hv' : PSpace.Unimod v := PSpace.unimod_of_isUnit (isUnit_iff_ne_zero.mpr hj)
  let w := PSpace.ofVec v hv'
  let g : Sp K ⟶ PSpace (Fin 3) := w.hom
  let u : Sp K ⟶ space K := prod.lift (𝟙 _) g
  have hco : PSpace.HasCoords g (fun j => Sp.raw (v j)) :=
    (PSpace.rep_ofVec v hv').hasCoords
  let z := u (show Sp K from closedPoint K)
  have hzi (i : Fin 3) (hi : v i = 0) : ¬ IsUnit (PSpace.relX (Sp K) i z) := by
    have hh := hco.choose_spec i
    change _ = Sp.raw (v i) at hh
    rw [hi, map_zero] at hh
    have hh' : g.rawMap (PSpace.X i) = 0 :=
      ((Exists.choose hco).isUnit.mul_right_eq_zero).mp hh
    have hu0 : u.rawMap (PSpace.relX (Sp K) i) = 0 := by
      simpa only [u, PSpace.prod_lift_rawMap_relX] using hh'
    intro hz
    have hu := (u.isUnit_rawMap _ (show Sp K from closedPoint K)).mpr hz
    rw [hu0] at hu
    exact hu.ne_zero rfl
  have hz := h z hzi
  by_contra hn
  have he : (Scheme.Hom.polyRaw (𝟙 (Sp K)) (fun j => Sp.raw (v j))) P =
      Sp.raw (MvPolynomial.eval v P) := by
    have he' : Scheme.Hom.polyRaw (𝟙 (Sp K)) (fun j => Sp.raw (v j)) =
        Sp.raw.comp (MvPolynomial.eval v) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [Scheme.Hom.polyRaw, Scheme.Hom.spCoord]
      · intro j
        simp
    rw [he']
    rfl
  have hu : IsUnit ((Scheme.Hom.polyRaw (𝟙 (Sp K)) (fun j => Sp.raw (v j))) P) := by
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hn).map Sp.raw
  have he' := hco.polyRaw_eq (𝟙 (Sp K)) hp
  rw [he'] at hu
  have hu' := (IsUnit.mul_iff.mp hu).2
  apply hz
  exact (u.isUnit_rawMap _ (show Sp K from closedPoint K)).mp
    (hu'.map (Pi.evalRingHom _ (show Sp K from closedPoint K)))

private theorem dvd_X_of_eval_zero {K : Type} [Field K] [Infinite K]
    (P : MvPolynomial (Fin 3) K) (i : Fin 3)
    (h : ∀ v : Fin 3 → K, v i = 0 → MvPolynomial.eval v P = 0) :
    MvPolynomial.X i ∣ P := by
  classical
  let f : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval (fun j => if j = i then 0 else MvPolynomial.X j)
  have hf : f P = 0 := by
    apply MvPolynomial.funext
    intro v
    have he : (MvPolynomial.eval v).comp f.toRingHom =
        MvPolynomial.eval (fun j => if j = i then 0 else v j) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [f]
      · intro j; by_cases hj : j = i <;> simp [f,hj]
    change (MvPolynomial.eval v).comp f.toRingHom P = _
    rw [he, map_zero]
    exact h _ (by simp)
  have hd (Q : MvPolynomial (Fin 3) K) : MvPolynomial.X i ∣ Q - f Q := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [f]
    | add P Q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X P j hp =>
      by_cases hj : j = i
      · subst j
        simp [f]
      · have he : f (MvPolynomial.X j) = MvPolynomial.X j := by simp [f,hj]
        rw [map_mul, he, ← sub_mul]
        exact dvd_mul_of_dvd_left hp _
  simpa [hf] using hd P

private theorem homogeneous_of_X_div {K : Type} [Field K] {n : ℕ}
    (i : Fin 3) {P Q : MvPolynomial (Fin 3) K}
    (hp : P.IsHomogeneous (n+1)) (he : P = MvPolynomial.X i * Q) :
    Q.IsHomogeneous n := by
  classical
  intro m hm
  have hh : Finsupp.degree (Finsupp.single i 1 + m) = n+1 := by
    by_contra hn
    have hz := hp.coeff_eq_zero hn
    rw [he, MvPolynomial.coeff_X_mul] at hz
    exact hm hz
  change (Finsupp.weight (fun _ : Fin 3 => (1:ℕ))) m = n
  rw [← Finsupp.degree_eq_weight_one]
  rw [map_add, Finsupp.degree_single] at hh
  omega

theorem divide_on_hyperplane {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (i : Fin 3) (P : MvPolynomial (Fin 3) K) (hp : P.IsHomogeneous (n+1))
    (h : ∀ z : space K, ¬ IsUnit (PSpace.relX (Sp K) i z) → ¬ IsUnit (PSpace.poly P z)) :
    ∃ Q : MvPolynomial (Fin 3) K, Q.IsHomogeneous n ∧ P = MvPolynomial.X i * Q := by
  classical
  have hd : MvPolynomial.X i ∣ P := dvd_X_of_eval_zero P i
    (fun v hv => by
      by_cases hv' : ∃ j, v j ≠ 0
      · exact eval_zero_of_plane_nonunit P hp v hv' (fun z hz => h z (hz i hv))
      · push Not at hv'
        have : v = 0 := funext hv'
        subst v
        rw [MvPolynomial.eval_zero]
        exact hp.coeff_eq_zero (by simp))
  obtain ⟨Q,hQ⟩ := hd
  exact ⟨Q,homogeneous_of_X_div i hp hQ,hQ⟩

theorem poly_injective_homogeneous {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {d : ℕ} {P Q : MvPolynomial (Fin 3) K}
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (he : PSpace.poly P = PSpace.poly Q) : P = Q := by
  classical
  have hpq : (P-Q).IsHomogeneous d := hp.sub hq
  have hzero (v : Fin 3 → K) (hv : ∃ j, v j ≠ 0) :
      MvPolynomial.eval v (P-Q) = 0 := by
    apply eval_zero_of_plane_nonunit (P-Q) hpq v hv
    intro z _
    rw [map_sub, he, sub_self]
    exact not_isUnit_zero
  have hz : P-Q = 0 := by
    apply MvPolynomial.funext
    intro v
    by_cases hv : ∃ j, v j ≠ 0
    · simpa using hzero v hv
    · push Not at hv
      have hv' : v = 0 := funext hv
      subst v
      by_cases hd : d = 0
      · subst d
        have hh := PSpace.hom_eval_scale hpq (MvPolynomial.eval (0 : Fin 3 → K))
          (MvPolynomial.eval (fun _ => (1:K))) 0 (by simp) (by simp)
        simpa [hzero (fun _ => 1) ⟨0,one_ne_zero⟩] using hh
      · have hh := PSpace.hom_eval_scale hpq (MvPolynomial.eval (0 : Fin 3 → K))
          (MvPolynomial.eval (fun _ => (1:K))) 0 (by simp) (by simp)
        simpa [zero_pow hd] using hh
  exact sub_eq_zero.mp hz

end DML.ProjectivePlane
