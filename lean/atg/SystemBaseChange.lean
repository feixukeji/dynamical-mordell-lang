import BoundarySystem
import SystemLabels
import LabelConjugacy
import FrameTransport

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification DML.Extension

set_option backward.isDefEq.respectTransparency false in
theorem plane_raw_value {K F : Type} [Field K] [Field F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    (he : g ≫ dropPlane e = dropPlane e ≫ f) (s : (space K).Raw) (z : space F) :
    g.rawMap ((dropPlane e).rawMap s) z =
      (dropPlane e).mapOs z (f.rawMap s (dropPlane e z)) := by
  have hh := congrArg (fun h => Scheme.Hom.rawMap h s) he
  rw [Scheme.Hom.comp_rawMap g (dropPlane e), Scheme.Hom.comp_rawMap (dropPlane e) f,
    RingHom.comp_apply, RingHom.comp_apply] at hh
  exact congrFun hh z

set_option backward.isDefEq.respectTransparency false in
theorem plane_error_value {K F : Type} [Field K] [Field F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    (he : g ≫ dropPlane e = dropPlane e ≫ f) (z : space F) (s t : (space K).Raw)
    (a : (space K).Os (dropPlane e z)) (d : ℕ) :
    g.rawMap ((dropPlane e).rawMap t) z -
        (dropPlane e).mapOs z a * (((dropPlane e).rawMap s) z)^d =
      (dropPlane e).mapOs z (f.rawMap t (dropPlane e z) - a * (s (dropPlane e z))^d) := by
  simp only [plane_raw_value e he, map_sub, map_mul, map_pow, Scheme.Hom.rawMap_apply]

set_option backward.isDefEq.respectTransparency false in
theorem plane_power_value {K F : Type} [Field K] [Field F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    (he : g ≫ dropPlane e = dropPlane e ≫ f) (z : space F) (s : (space K).Raw)
    {d : ℕ} {u : (space K).Rawˣ} (hs : f.rawMap s = u.val * s^d) :
    g.rawMap ((dropPlane e).rawMap s) z =
      (dropPlane e).mapOs z (u.val (dropPlane e z)) * (((dropPlane e).rawMap s) z)^d := by
  rw [plane_raw_value e he, hs]
  change (dropPlane e).mapOs z (u.val (dropPlane e z) * (s (dropPlane e z))^d) = _
  rw [map_mul, map_pow, Scheme.Hom.rawMap_apply]

set_option backward.isDefEq.respectTransparency false in
theorem boundary_label_value {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)
    (p : BoundaryLabel g m) :
    (boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm p).val = dropPlane e p.val := rfl

set_option backward.isDefEq.respectTransparency false in
theorem boundary_label_residue {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)
    (p : BoundaryLabel g m)
    (σ : (space K).Os (boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm p).val →+* K)
    [IsLocalHom σ]
    (hσ : ∀ k, σ ((base K).spOs _ k) = k)
    (τ : (space F).Os p.val →+* F) [IsLocalHom τ]
    (hτ : ∀ k, τ ((base F).spOs p.val k) = k)
    (a : (space K).Os (boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm p).val) :
    τ ((dropPlane e).mapOs p.val a) = Sp.pre e (σ a) := by
  exact plane_residue_change e p.val σ hσ τ hτ a

theorem boundary_system_semiconj {K F : Type} [Field K] [Field F]
    {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    {l : Line K} {m : Line F} (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier) (φ : K →+* F)
    (e : BoundaryLabel g m ≃ BoundaryLabel f l)
    (he : ∀ p, e (labelStep hm p) = labelStep hl (e p)) (d : ℕ)
    (a b u : BoundaryLabel f l → K) :
    Semiconj (fun x : K × BoundaryLabel f l => (φ x.1, e.symm x.2))
      (systemStep hl d a b u)
      (systemStep hm d (fun p => φ (a (e p))) (fun p => φ (b (e p)))
        (fun p => φ (u (e p)))) :=
  systemStep_semiconj hl hm φ e he d a b u _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def BoundarySystem.pull {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)
    (S : BoundarySystem f l d hl) : BoundarySystem g m d hm := by
  classical
  let j := dropPlane e
  let E := boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm
  have hv (p : BoundaryLabel g m) : (E p).val = j p.val := rfl
  let J (p : BoundaryLabel g m) : (space K).Os (E p).val →+* (space F).Os p.val :=
    j.mapOs' p.val (E p).val (hv p).symm
  have hval (p : BoundaryLabel g m) (s : (space K).Raw) :
      J p (s (E p).val) = j.rawMap s p.val := by
    have aux (x : space K) (hx : j p.val = x) :
        j.mapOs' p.val x hx (s x) = j.rawMap s p.val := by
      subst x
      rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
    exact aux _ (hv p).symm
  have hvalf (p : BoundaryLabel g m) (s : (space K).Raw) :
      J p (f.rawMap s (E p).val) = g.rawMap (j.rawMap s) p.val := by
    rw [hval, plane_raw_value e he]
    rfl
  choose n hn using fun p : BoundaryLabel g m => line_change e (S.m (E p))
  have hne (p : BoundaryLabel g m) : m.carrier ≠ (n p).carrier := by
    intro hh
    apply S.different (E p)
    ext y
    obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback (plane_square e) y
      (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
    subst y
    change x ∈ (⇑j) ⁻¹' l.carrier ↔ x ∈ (⇑j) ⁻¹' (S.m (E p)).carrier
    unfold j
    rw [hlm, hn, hh]
  have hreg (s : (space K).Raw) (hs : (hyperplane K).Reg s) :
      (hyperplane F).Reg (j.rawMap s) := by
    have hh := hs.pull j
    rw [show j.lineMap (hyperplane K) = hyperplane F from hyperplane_change e] at hh
    exact hh
  choose τ hτ hτ' using fun p : BoundaryLabel g m =>
    exists_stalk_coefficient_retraction (base F) p.val p.property.2.1
  have hcoef (p : BoundaryLabel g m) (a : (space K).Os (E p).val) :
      τ p (J p a) = Sp.pre e (S.σ (E p) a) := by
    have := S.localHom (E p)
    have := hτ p
    have aux (x : space K) (hx : j p.val = x)
        (σ : (space K).Os x →+* K) [IsLocalHom σ]
        (hσ : ∀ k, σ ((base K).spOs x k) = k) (v : (space K).Os x) :
        τ p (j.mapOs' p.val x hx v) = Sp.pre e (σ v) := by
      subst x
      rw [Scheme.Hom.mapOs'_rfl]
      exact plane_residue_change e p.val σ hσ (τ p) (hτ' p) v
    exact aux _ (hv p).symm (S.σ (E p)) (S.coeff (E p)) a
  let U := Units.map j.rawMap.toMonoidHom S.u
  refine ⟨j.rawMap S.s, U, hreg _ S.regularS, ?_, ?_,
    n, (fun p => j.rawMap (S.t (E p))), ?_, hne, ?_, ?_,
    τ, hτ, hτ', (fun p => J p (S.a (E p))), (fun p => J p (S.b (E p))),
    (fun p => (S.unitA (E p)).map _), ?_, ?_⟩
  · intro z
    rw [j.isUnit_rawMap, S.equationS]
    exact Set.ext_iff.mp hlm z
  · have hh : g.rawMap (j.rawMap S.s) = j.rawMap (f.rawMap S.s) := by
      funext z
      exact plane_raw_value e he _ _
    rw [hh, S.powerS, map_mul, map_pow]
    rfl
  · intro p
    rw [← hn p]
    change j p.val ∈ (S.m (E p)).carrier
    rw [← hv p]
    exact S.incidence (E p)
  · intro p
    exact hreg _ (S.regular (E p))
  · intro p z
    rw [j.isUnit_rawMap, S.equation]
    exact Set.ext_iff.mp (hn p) _
  · intro p
    have hh := congrArg (J p) (S.pullT (E p))
    rw [map_add, map_mul, map_pow, map_mul] at hh
    rw [hvalf, hval, hval] at hh
    have hE : E (labelStep hm p) = labelStep hl (E p) :=
      boundaryLabelEquiv_step e hf hg he hd hp l m hl hm hlm p
    rw [hE]
    exact hh
  · intro p k hk hkd hfull
    have hfull' : fibreIdeal g p.val ≤ maximalIdeal ((space F).Os p.val)^k := by
      change fibreIdeal (morphismIterate g 1) p.val ≤ _ at hfull
      simpa only [show morphismIterate g 1 = g by simp [morphismIterate]] using hfull
    have hs : IsPullback j (base F) (base K) e := plane_square e
    have hclosed : IsClosed {j p.val} := hv p ▸ (E p).property.2.1
    have hh := (DML.Extension.fibreIdeal_pow_iff (base K) (base F) j e hs f g he
      p.val hclosed k).mp hfull'
    rw [← hv p] at hh
    have hh' : localIdeal f (E p).val 1 ≤ maximalIdeal ((space K).Os (E p).val)^k := by
      change fibreIdeal (morphismIterate f 1) (E p).val ≤ _
      rwa [show morphismIterate f 1 = f by simp [morphismIterate]]
    have hb := S.order (E p) k hk hkd hh'
    have hb' := Ideal.mem_map_of_mem (J p) hb
    rw [Ideal.map_pow] at hb'
    exact (Ideal.pow_right_mono (map_maximalIdeal_le (J p)) _) hb'

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem BoundarySystem.pull_coeff {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)
    (S : BoundarySystem f l d hl)
    (p : BoundaryLabel g m) :
    let E := boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm
    let T := S.pull e hf hg he hd hp l m hl hm hlm
    T.σ p (T.a p) = Sp.pre e (S.σ (E p) (S.a (E p))) ∧
    T.σ p (T.b p) = Sp.pre e (S.σ (E p) (S.b (E p))) ∧
    T.σ p (T.u.val p.val) = Sp.pre e (S.σ (E p) (S.u.val (E p).val)) := by
  classical
  let E := boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm
  let T := S.pull e hf hg he hd hp l m hl hm hlm
  have hv (p : BoundaryLabel g m) : (E p).val = dropPlane e p.val := rfl
  have hcoef (p : BoundaryLabel g m) (a : (space K).Os (E p).val) :
      T.σ p ((dropPlane e).mapOs' p.val (E p).val (hv p).symm a) =
        Sp.pre e (S.σ (E p) a) := by
    have := S.localHom (E p)
    have := T.localHom p
    have aux (x : space K) (hx : dropPlane e p.val = x)
        (σ : (space K).Os x →+* K) [IsLocalHom σ]
        (hσ : ∀ k, σ ((base K).spOs x k) = k) (v : (space K).Os x) :
        T.σ p ((dropPlane e).mapOs' p.val x hx v) = Sp.pre e (σ v) := by
      subst x
      rw [Scheme.Hom.mapOs'_rfl]
      exact plane_residue_change e p.val σ hσ (T.σ p) (T.coeff p) v
    exact aux _ (hv p).symm (S.σ (E p)) (S.coeff (E p)) a
  have ha (p : BoundaryLabel g m) :
      T.σ p (T.a p) = Sp.pre e (S.σ (E p) (S.a (E p))) := by
    exact hcoef p (S.a (E p))
  have hb (p : BoundaryLabel g m) :
      T.σ p (T.b p) = Sp.pre e (S.σ (E p) (S.b (E p))) := by
    exact hcoef p (S.b (E p))
  have hu (p : BoundaryLabel g m) :
      T.σ p (T.u.val p.val) = Sp.pre e (S.σ (E p) (S.u.val (E p).val)) := by
    have hh := hcoef p (S.u.val (E p).val)
    have heq : T.u.val p.val =
        (dropPlane e).mapOs' p.val (E p).val (hv p).symm (S.u.val (E p).val) := by
      have aux (x : space K) (hx : dropPlane e p.val = x) :
          (dropPlane e).mapOs' p.val x hx (S.u.val x) = (dropPlane e).rawMap S.u.val p.val := by
        subst x
        rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
      exact (aux _ (hv p).symm).symm
    rw [heq]
    exact hh
  exact ⟨ha p, hb p, hu p⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem BoundarySystem.pull_semiconj {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)
    (S : BoundarySystem f l d hl) :
    Semiconj (fun x : K × BoundaryLabel f l =>
      (Sp.pre e x.1, (boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm).symm x.2))
      S.step (S.pull e hf hg he hd hp l m hl hm hlm).step := by
  classical
  let E := boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm
  let T := S.pull e hf hg he hd hp l m hl hm hlm
  have hv (p : BoundaryLabel g m) : (E p).val = dropPlane e p.val := rfl
  have hcoef (p : BoundaryLabel g m) (a : (space K).Os (E p).val) :
      T.σ p ((dropPlane e).mapOs' p.val (E p).val (hv p).symm a) =
        Sp.pre e (S.σ (E p) a) := by
    have := S.localHom (E p)
    have := T.localHom p
    have aux (x : space K) (hx : dropPlane e p.val = x)
        (σ : (space K).Os x →+* K) [IsLocalHom σ]
        (hσ : ∀ k, σ ((base K).spOs x k) = k) (v : (space K).Os x) :
        T.σ p ((dropPlane e).mapOs' p.val x hx v) = Sp.pre e (σ v) := by
      subst x
      rw [Scheme.Hom.mapOs'_rfl]
      exact plane_residue_change e p.val σ hσ (T.σ p) (T.coeff p) v
    exact aux _ (hv p).symm (S.σ (E p)) (S.coeff (E p)) a
  have ha (p : BoundaryLabel g m) :
      T.σ p (T.a p) = Sp.pre e (S.σ (E p) (S.a (E p))) := by
    exact hcoef p (S.a (E p))
  have hb (p : BoundaryLabel g m) :
      T.σ p (T.b p) = Sp.pre e (S.σ (E p) (S.b (E p))) := by
    exact hcoef p (S.b (E p))
  have hu (p : BoundaryLabel g m) :
      T.σ p (T.u.val p.val) = Sp.pre e (S.σ (E p) (S.u.val (E p).val)) := by
    have hh := hcoef p (S.u.val (E p).val)
    have heq : T.u.val p.val =
        (dropPlane e).mapOs' p.val (E p).val (hv p).symm (S.u.val (E p).val) := by
      have aux (x : space K) (hx : dropPlane e p.val = x) :
          (dropPlane e).mapOs' p.val x hx (S.u.val x) = (dropPlane e).rawMap S.u.val p.val := by
        subst x
        rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
      exact (aux _ (hv p).symm).symm
    rw [heq]
    exact hh
  have hh := systemStep_semiconj hl hm (Sp.pre e) E
    (boundaryLabelEquiv_step e hf hg he hd hp l m hl hm hlm) d
    (fun p => S.σ p (S.a p)) (fun p => S.σ p (S.b p))
    (fun p => S.σ p (S.u.val p.val))
    (fun p => T.σ p (T.a p)) (fun p => T.σ p (T.b p))
    (fun p => T.σ p (T.u.val p.val)) ha hb hu
  exact hh

set_option maxHeartbeats 4000000 in
theorem lift_boundary_system {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (e : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)
    (S : BoundarySystem f l d hl) :
    ∃ T : BoundarySystem g m d hm, ∀ (n : ℕ) (p : BoundaryLabel g m),
      S.step^[n] (0, boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm p) =
          (0, boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm p) ↔
        T.step^[n] (0,p) = (0,p) := by
  let E := boundaryLabelEquiv e hf hg he hd hp l m hl hm hlm
  let T := S.pull e hf hg he hd hp l m hl hm hlm
  have hh := S.pull_semiconj e hf hg he hd hp l m hl hm hlm
  refine ⟨T, ?_⟩
  intro n p
  have hh' := label_embedding (Sp.pre e) E.symm E.symm.injective S.step T.step hh n (E p)
  rw [E.symm_apply_apply] at hh'
  simpa only [map_zero] using hh'

end DML.ProjectivePlane
